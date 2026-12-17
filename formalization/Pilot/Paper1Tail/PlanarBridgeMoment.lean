import Pilot.Paper1Tail.PlanarBridgeLift
import Pilot.Paper1Tail.PlanarBridgeFiber
import Pilot.Paper1Tail.PlanarBridgeCounts

/-! For the two observed cells the full-lattice count moment can be
computed on the bottom-cell graph. Only the finite dependency window
for these cells needs to match the actual recursive algorithm. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {Q K J : Type} [DecidableEq Q] [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
set_option maxHeartbeats 2100000

theorem projected_moment (e : Node Q ↪ K) (k : ℕ) (d : J) (Λ : ℝ)
    (L : Node Q → ℕ) (P : Node Q → Finset (Node Q)) (b : Node Q → ℝ)
    (T : Node Q → Finset J) (W : Node Q → J → ℝ) (R : Node Q → J → Fin 3 → Node Q)
    (X : Positions Q) (L' : K → ℕ) (P' : K → Finset K) (β' : K → J → K → ℝ)
    (b' : K → ℝ) (T' : K → Finset J) (W' : K → J → ℝ) (A B : Finset (Node Q))
    (h : Layered L P) :
    let U := window L P (A ∪ B)
    let β := arrows R (fun t v => bary (displacement X R t v))
    (∀ i ∈ U, P' (e i) = (P i).map e) → (∀ i ∈ U, b' (e i) = b i) →
    (∀ i ∈ U, L' (e i) = L i) → (∀ i ∈ U, T' (e i) = T i) →
    (∀ i ∈ U, ∀ p ∈ T i, W' (e i) p = W i p) →
    (∀ i ∈ U, ∀ j ∈ P i, ∀ p ∈ T j, 0 < W j p → β' (e j) p (e i) = β j p i) →
    (∀ i ∈ U, 0 < ∑ p ∈ T i, W i p) →
    (∫ ω, ∫ u, (raw k d Λ L' P' β' b' T' W' (A.map e) ω u - ∑ n ∈ A, b n) *
      (raw k d Λ L' P' β' b' T' W' (B.map e) ω u - ∑ n ∈ B, b n) ∂iid uniform K ∂iid uniform K) =
      moment L P T W R A B k b d Λ X := by
  intro U β hp hb hl ht hw hβ hz
  have hsub := self_window L P (A ∪ B)
  exact raw_moment e k d Λ (window_closed L P h (A ∪ B)) hp hb hl ht hw hβ hz A B
    (Finset.Subset.trans subset_union_left hsub) (Finset.Subset.trans subset_union_right hsub) _ _

#print axioms projected_moment
end Paper1Tail.Planar.Bridge
end
