import Pilot.Paper1Tail.PlanarBridgeMoment
import Pilot.Paper1Tail.PlanarBridgeJoint

/-! The four raw nodes at each original lattice center, with the centering
constant obtained by adding their four base loads. The matching equations
are restricted to the two finite recursion trees. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling Paper1Tail.Kernel
open Paper1Tail.PlanarFill (CountMarks countLaw)
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {Q C J : Type} [DecidableEq Q] [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
set_option maxHeartbeats 2000000

theorem fiber_moment (g : Q ↪ C) (k : ℕ) (d : J) (Λ : ℝ)
    (L : Node Q → ℕ) (P : Node Q → Finset (Node Q)) (b : Node Q → ℝ)
    (T : Node Q → Finset J) (W : Node Q → J → ℝ) (R : Node Q → J → Fin 3 → Node Q)
    (X : Positions Q) (L' : Node C → ℕ) (P' : Node C → Finset (Node C))
    (β' : Node C → J → Node C → ℝ) (b' : Node C → ℝ)
    (T' : Node C → Finset J) (W' : Node C → J → ℝ) (a c : Q) (x y : ℝ)
    (ha : ∀ j, b (j,a) = x / 4) (hc : ∀ j, b (j,c) = y / 4) (h : Layered L P) :
    let e := embedNode g
    let U := window L P (fiber a ∪ fiber c)
    let β := arrows R (fun t v => bary (displacement X R t v))
    (∀ i ∈ U, P' (e i) = (P i).map e) → (∀ i ∈ U, b' (e i) = b i) →
    (∀ i ∈ U, L' (e i) = L i) → (∀ i ∈ U, T' (e i) = T i) →
    (∀ i ∈ U, ∀ p ∈ T i, W' (e i) p = W i p) →
    (∀ i ∈ U, ∀ j ∈ P i, ∀ p ∈ T j, 0 < W j p → β' (e j) p (e i) = β j p i) →
    (∀ i ∈ U, 0 < ∑ p ∈ T i, W i p) →
    (∫ u, (raw k d Λ L' P' β' b' T' W' (fiber (g a)) u.1 u.2 - x) *
      (raw k d Λ L' P' β' b' T' W' (fiber (g c)) u.1 u.2 - y) ∂countLaw (Node C)) =
      moment L P T W R (fiber a) (fiber c) k b d Λ X := by
  intro e U β hp hb hl ht hw hβ hz
  have hh := projected_moment (embedNode g) k d Λ L P b T W R X L' P' β' b' T' W' (fiber a) (fiber c)
    h hp hb hl ht hw hβ hz
  rw [fiber_map,fiber_map,fiber_sum a ha,fiber_sum c hc] at hh
  exact (raw_joint k d Λ L' P' β' b' T' W' (fiber (g a)) (fiber (g c)) x y).trans hh

#print axioms fiber_moment
end Paper1Tail.Planar.Bridge
end
