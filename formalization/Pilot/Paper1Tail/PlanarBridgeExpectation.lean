import Pilot.Paper1Tail.PlanarBridgeCounts

/-! Average the two centered counts also over the geometry. Levels,
predecessors, tables and recipients may all depend on the outcome.
All table hypotheses are pointwise structural conditions required only
almost everywhere. Integrability follows from the geometric estimate. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped ENNReal Function
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε S : ℝ} {Q P I J : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ)
  [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I] [Countable Q]
  [DecidableEq Q] [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
  (C : Q → Set Plane) (h : ∀ q, 0 < volume.real (C q))
  (ha : ∀ q k, 0 < a q k) (hi : ∀ q k, i q k ∈ s q k)
  (hw : ∀ q k, ∀ l ∈ s q k, 0 ≤ w q k l) (hx : ∀ q k, w q k (i q k) = a q k)
  (ht : ∀ q k, ∑ l ∈ s q k, w q k l = a q (k+1)) (hzero : ∀ q, a q 0 = volume.real (C q))
  (hm : ∀ q, MeasurableSet (C q)) (hd : Pairwise (Disjoint on C)) (hc : ⋃ q, C q = Set.univ)
  (hb : ∀ q j, 2*a q j ≤ a q (j+1))
include h ha hi hw hx ht hzero hm hd hc hb
set_option maxHeartbeats 2800000

theorem geometric_counts (L : Pool P × Positions Q → Node Q → ℕ)
    (preds : Pool P × Positions Q → Node Q → Finset (Node Q))
    (T : Pool P × Positions Q → Node Q → Finset J)
    (W : Pool P × Positions Q → Node Q → J → ℝ)
    (R : Pool P × Positions Q → Node Q → J → Fin 3 → Node Q)
    (A B : Finset (Node Q)) (k : ℕ) (b₀ : Node Q → ℝ) (d : J) (Λ : ℝ)
    (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hE : MeasurableSet E) (hF : MeasurableSet F) (hv : volume E ≠ ⊤)
    (hk : 1 ≤ k)
    (hgeom : ∀ᵐ z ∂(poolLaw P).prod (locations C h),
      (∀ n, z.2 n ∈ E ↔ n ∈ A) ∧ (∀ n, z.2 n ∈ F ↔ n ∈ B) ∧ Layered (L z) (preds z) ∧
      (∀ n, 1 ≤ variance Λ (T z) (W z) n ∧ variance Λ (T z) (W z) n ≤ (k:ℝ)^2) ∧
      (∀ n, 0 < ∑ b ∈ T z n, W z n b) ∧ (∀ n, ∀ b ∈ T z n, 0 ≤ W z n b) ∧
      (∀ n, ∀ b ∈ T z n, W z n b ≠ 0 → ∀ t, (R z n b t).1 = n.1.succAbove t) ∧
      (∀ n, ∀ b ∈ T z n, W z n b ≠ 0 → ∀ t, n ∈ preds z (R z n b t)) ∧
      (∀ n, ∀ b ∈ T z n, W z n b ≠ 0 → ∀ b' ∈ T z n, W z n b' ≠ 0 → R z n b = R z n b' → b = b') ∧
      (∀ n, ∀ b ∈ T z n, W z n b ≠ 0 → W z n b =
        rowMass p i s w a (L z n) n.1 (pack n (R z n b)) z ε (S*100^(L z n))) ∧
      (∀ j c q, rowMass p i s w a j c q z ε (S*100^j) ≠ 0 → L z (c,q c) = j ∧
        ∃ b ∈ T z (c,q c), W z (c,q c) b ≠ 0 ∧
        ∀ t, R z (c,q c) b t = (c.succAbove t,q (c.succAbove t)))) :
    let μ := (poolLaw P).prod (locations C h)
    let m := fun z : Pool P × Positions Q => moment (L z) (preds z) (T z) (W z) (R z) A B k b₀ d Λ z.2
    Integrable m μ ∧ (∫ z, m z ∂μ) = 4*Λ*H ε S E F := by
  intro μ m
  obtain ⟨_,_,_,hg,heq⟩ := geometric_integral p i s w a C h ha hi hw hx ht hzero hm hd hc hb
    he hε hs hE hF hv Λ
  have hmatch : m =ᵐ[μ] fun z => ∑' j, total (columns p i s w a ε S E F) Λ j z := by
    filter_upwards [hgeom] with z hz
    obtain ⟨h₁,h₂,hl,hvar,hpos,hn,hcol,hpred,hinj,hwgt,hcover⟩ := hz
    exact averaged_to_columns p i s w a z (L z) (preds z) (T z) (W z) (R z) A B k b₀ d Λ he hε hs
      h₁ h₂ hl hk hvar hpos hn hcol hpred hinj hwgt hcover
  exact ⟨hg.congr hmatch.symm,(integral_congr_ae hmatch).trans heq⟩

#print axioms geometric_counts
end Paper1Tail.Planar.Bridge
end
