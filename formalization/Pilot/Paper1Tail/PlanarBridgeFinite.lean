import Pilot.Paper1Tail.PlanarBridgeRows
import Pilot.Paper1Tail.PlanarBridgeIntegral
import Pilot.Paper1Tail.PlanarBridgeDiscrete

/-! The finite tables may contain zero entries. Only the nonzero weights
must label distinct recipient triples, with their stated geometric mass.
Coverage is required for nonzero masses, independently of the two tests. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε S : ℝ} {Q P I J : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ) (z : Pool P × Positions Q)
set_option maxHeartbeats 2100000

theorem mass_ne_of_column_ne {j : ℕ} {c : Fin 4} {q : Fin 4 → Q}
    (h : columns p i s w a ε S E F j c q z ≠ 0) :
    rowMass p i s w a j c q z ε (S*100^j) ≠ 0 := by
  intro hzero
  apply h
  rw [columns,entry,weighted,select_eq,← mul_assoc]
  unfold rowMass at hzero
  rw [hzero,zero_mul]

variable [DecidableEq Q] (L : Node Q → ℕ) (preds : Node Q → Finset (Node Q))
  (T : Node Q → Finset J) (W : Node Q → J → ℝ) (R : Node Q → J → Fin 3 → Node Q)
  (A B U : Finset (Node Q))

theorem finite_columns (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hE : ∀ n, z.2 n ∈ E ↔ n ∈ A) (hF : ∀ n, z.2 n ∈ F ↔ n ∈ B)
    (hsub : touch preds A ⊆ U)
    (hcol : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ k, (R n b k).1 = n.1.succAbove k)
    (hpred : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ k, n ∈ preds (R n b k))
    (hinj : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ d ∈ T n, W n d ≠ 0 → R n b = R n d → b = d)
    (hwgt : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → W n b =
      rowMass p i s w a (L n) n.1 (pack n (R n b)) z ε (S*100^(L n)))
    (hcover : ∀ j c q, rowMass p i s w a j c q z ε (S*100^j) ≠ 0 → L (c,q c) = j ∧
      ∃ b ∈ T (c,q c), W (c,q c) b ≠ 0 ∧ ∀ k, R (c,q c) b k = (c.succAbove k,q (c.succAbove k)))
    (Λ : ℝ) :
    let β := arrows R (fun t v => bary (displacement z.2 R t v))
    ∑ n ∈ U, ∑ b ∈ T n, Λ * W n b * (charge preds β A n b * charge preds β B n b) =
      ∑' j, total (columns p i s w a ε S E F) Λ j z := by
  intro β
  let g := fun n b => charge preds β A n b * charge preds β B n b
  let f := fun j c q => columns p i s w a ε S E F j c q z
  have hv (n) (b) (hb : b ∈ T n) (hw : W n b ≠ 0) :
      W n b * g n b = f (L n) n.1 (pack n (R n b)) := by
    have hx : z.2 n = positions4 (pack n (R n b)) z.2 n.1 := by
      rw [positions4,pack_source]
    have hy (k) : z.2 (R n b k) = positions4 (pack n (R n b)) z.2 (n.1.succAbove k) := by
      rw [positions4,pack_target]
      exact congrArg z.2 (Prod.ext (hcol n b hb hw k) rfl)
    rw [hwgt n b hb hw]
    exact (entry_discrete p i s w a preds R z.2 A B (L n) n.1 (pack n (R n b)) z hE hF
      (hpred n b hb hw) hx hy he hε (show 0 < S*100^(L n) by positivity)).symm
  refine table_sum L T W R U Λ g f hcol hinj hv ?_
  intro j c q hf
  obtain ⟨hl,b,hb,hw,hr⟩ := hcover j c q (mass_ne_of_column_ne p i s w a z hf)
  refine ⟨hsub ?_,hl,b,hb,hw,hr⟩
  by_contra hn
  have hz : charge preds β A (c,q c) b = 0 := coeff_off preds (fun n => β n b) hn
  have heq := hv (c,q c) b hb hw
  rw [hl,pack_eq hr] at heq
  apply hf
  refine heq.symm.trans ?_
  unfold g
  rw [hz,zero_mul,mul_zero]

#print axioms mass_ne_of_column_ne
#print axioms finite_columns
end Paper1Tail.Planar.Bridge
end
