import Pilot.Paper1Tail.PlanarBridgeFinite

/-! Average first over the rounding marks, then over the recipient marks.
At each fixed admissible geometry the result is the full column series. -/
open MeasureTheory Metric Set Paper1Tail.Kernel Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {E F : Set Plane} {ε S : ℝ} {Q P I J : Type}
  (p : Q → ℕ → P) (i : Q → ℕ → I) (s : Q → ℕ → Finset I) (w : Q → ℕ → I → ℝ)
  (a : Q → ℕ → ℝ) (z : Pool P × Positions Q)
  [DecidableEq Q] [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
  (L : Node Q → ℕ) (preds : Node Q → Finset (Node Q)) (T : Node Q → Finset J)
  (W : Node Q → J → ℝ) (R : Node Q → J → Fin 3 → Node Q) (A B : Finset (Node Q))
  (k : ℕ) (b₀ : Node Q → ℝ) (d : J) (Λ : ℝ)
set_option maxHeartbeats 2400000

def residual (x : Positions Q) (ω u : Node Q → ℝ) :=
  let β := arrows R (fun t v => bary (displacement x R t v))
  count k L preds (fun n => β n (Paper1Tail.Planar.select d T W ω n)) b₀ (variance Λ T W) A u -
    ∑ n ∈ A, b₀ n

def moment (x : Positions Q) :=
  ∫ ω, ∫ u, residual L preds T W R A k b₀ d Λ x ω u * residual L preds T W R B k b₀ d Λ x ω u
    ∂iid uniform (Node Q) ∂iid uniform (Node Q)

theorem averaged_to_columns (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hE : ∀ n, z.2 n ∈ E ↔ n ∈ A) (hF : ∀ n, z.2 n ∈ F ↔ n ∈ B)
    (hl : Layered L preds) (hk : 1 ≤ k)
    (hv : ∀ n, 1 ≤ variance Λ T W n ∧ variance Λ T W n ≤ (k:ℝ)^2)
    (hz : ∀ n, 0 < ∑ b ∈ T n, W n b) (hw : ∀ n, ∀ b ∈ T n, 0 ≤ W n b)
    (hcol : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ k, (R n b k).1 = n.1.succAbove k)
    (hpred : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ k, n ∈ preds (R n b k))
    (hinj : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → ∀ d ∈ T n, W n d ≠ 0 → R n b = R n d → b = d)
    (hwgt : ∀ n, ∀ b ∈ T n, W n b ≠ 0 → W n b =
      rowMass p i s w a (L n) n.1 (pack n (R n b)) z ε (S*100^(L n)))
    (hcover : ∀ j c q, rowMass p i s w a j c q z ε (S*100^j) ≠ 0 → L (c,q c) = j ∧
      ∃ b ∈ T (c,q c), W (c,q c) b ≠ 0 ∧ ∀ k, R (c,q c) b k = (c.succAbove k,q (c.succAbove k)))
    : moment L preds T W R A B k b₀ d Λ z.2 =
      ∑' j, total (columns p i s w a ε S E F) Λ j z := by
  let β := arrows R (fun t v => bary (displacement z.2 R t v))
  let U := touch preds A ∪ touch preds B
  have ha : touch preds A ⊆ U := Finset.subset_union_left
  have hb : touch preds B ⊆ U := Finset.subset_union_right
  exact (averaged_counts preds β k L b₀ d T W Λ hl hk hv hz hw A B U ha hb).trans
    (finite_columns p i s w a z L preds T W R A B U he hε hs hE hF ha hcol hpred hinj hwgt hcover Λ)

#print axioms residual
#print axioms moment
#print axioms averaged_to_columns
end Paper1Tail.Planar.Bridge
end
