import Pilot.Paper1Tail.PlanarBridgePick
import Pilot.Paper1Tail.PlanarBridgeProjection
import Pilot.Paper1Tail.PlanarFillChoice

/-! Restrict the independent recipient and rounding labels. Every count
inside a closed region agrees for all rounding marks on one common
full-measure set of recipient marks. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I K J : Type} (e : I ↪ K) (k : ℕ) (d : J) (Λ : ℝ)
  {L : I → ℕ} {P : I → Finset I} {β : I → J → I → ℝ} {b : I → ℝ}
  {T : I → Finset J} {W : I → J → ℝ}
  {L' : K → ℕ} {P' : K → Finset K} {β' : K → J → K → ℝ} {b' : K → ℝ}
  {T' : K → Finset J} {W' : K → J → ℝ}
  [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
set_option maxHeartbeats 1600000

theorem raw_meas (A : Finset I) : Measurable (fun u : (I → ℝ) × (I → ℝ) =>
    raw k d Λ L P β b T W A u.1 u.2) :=
  Paper1Tail.PlanarFill.mixed_meas k L P β b (fun _ : Grid 2 => A) d T W Λ 0

variable {U : Finset I} (hc : ∀ i ∈ U, P i ⊆ U)
  (hp : ∀ i ∈ U, P' (e i) = (P i).map e) (hb : ∀ i ∈ U, b' (e i) = b i)
  (hl : ∀ i ∈ U, L' (e i) = L i) (ht : ∀ i ∈ U, T' (e i) = T i)
  (hw : ∀ i ∈ U, ∀ p ∈ T i, W' (e i) p = W i p)
  (hβ : ∀ i ∈ U, ∀ j ∈ P i, ∀ p ∈ T j, 0 < W j p → β' (e j) p (e i) = β j p i)
  (hz : ∀ i ∈ U, 0 < ∑ p ∈ T i, W i p)
include hc hp hb hl ht hw hβ hz

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
theorem raw_projection : ∀ᵐ ω ∂iid uniform K, ∀ u : K → ℝ, ∀ A : Finset I, A ⊆ U →
    raw k d Λ L' P' β' b' T' W' (A.map e) ω u =
    raw k d Λ L P β b T W A (project e ω) (project e u) := by
  have hs : ∀ᵐ v ∂iid uniform I, ∀ i ∈ U, Paper1Tail.Planar.select d T W v i ∈ T i ∧
      0 < W i (Paper1Tail.Planar.select d T W v i) :=
    (ae_ball_iff U.countable_toSet).mpr (fun i hi => select_mem d T W i (hz i hi))
  filter_upwards [(project_law e).quasiMeasurePreserving.ae hs] with ω hω
  intro u A ha
  refine raw_local e k d Λ ht hw hc hp hb hl (fun _ _ => rfl) (fun _ _ => rfl) ?_ A ha
  intro i hi j hj
  have hh := hω j (hc i hi hj)
  exact hβ i hi j hj _ hh.1 hh.2

theorem raw_moment (A B : Finset I) (ha : A ⊆ U) (hb' : B ⊆ U) (x y : ℝ) :
    (∫ ω, ∫ u, (raw k d Λ L' P' β' b' T' W' (A.map e) ω u - x) *
      (raw k d Λ L' P' β' b' T' W' (B.map e) ω u - y) ∂iid uniform K ∂iid uniform K) =
    ∫ ω, ∫ u, (raw k d Λ L P β b T W A ω u - x) * (raw k d Λ L P β b T W B ω u - y)
      ∂iid uniform I ∂iid uniform I := by
  have hm := raw_meas k d Λ (L:=L) (P:=P) (β:=β) (b:=b) (T:=T) (W:=W)
  let f := fun u : (I → ℝ) × (I → ℝ) => (raw k d Λ L P β b T W A u.1 u.2 - x) *
    (raw k d Λ L P β b T W B u.1 u.2 - y)
  have hf : Measurable f := ((hm A).sub measurable_const).mul ((hm B).sub measurable_const)
  refine Eq.trans ?_ (project_pair e hf)
  apply integral_congr_ae
  filter_upwards [raw_projection e k d Λ hc hp hb hl ht hw hβ hz] with ω hω
  exact integral_congr_ae (ae_of_all _ fun u => by simp only [f,hω u A ha,hω u B hb'])

#print axioms raw_meas
#print axioms raw_projection
#print axioms raw_moment
end Paper1Tail.Planar.Bridge
end
