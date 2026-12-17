import Pilot.Paper1Tail.PlanarTable
import Pilot.Paper1Full.Resampling

/-! Use independent uniform coordinates indexed by the infinite source
set. Each coordinate selects from its own finite table of candidates. -/
open MeasureTheory Finset Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
  (d : J) (T : I → Finset J) (w : I → J → ℝ)

def select (ω : I → ℝ) (i : I) := table d (T i) (w i) (ω i)

omit [MeasurableSingletonClass J] [Countable J] in
theorem select_meas (i : I) : Measurable (fun ω => select d T w ω i) :=
  pick_meas d (T i) (p:=fun _ j => w i j / ∑ l ∈ T i, w i l) (fun _ => measurable_const) (measurable_pi_apply i)

omit [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] in
theorem select_mem (i : I) (hz : 0 < ∑ j ∈ T i, w i j) :
    ∀ᵐ ω ∂iid uniform I, select d T w ω i ∈ T i ∧ 0 < w i (select d T w ω i) := by
  have h : MeasurePreserving (fun x : I → ℝ => x i) (iid uniform I) uniform :=
    ⟨measurable_pi_apply i,eval_law uniform i⟩
  filter_upwards [h.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)] with ω hu
  exact table_mem d (T i) (w i) hz hu

theorem select_integral (i : I) (hz : 0 < ∑ j ∈ T i, w i j)
    (hw : ∀ p ∈ T i, 0 ≤ w i p) (Λ : ℝ) (f : J → ℝ) :
    Integrable (fun ω => (Λ * ∑ p ∈ T i, w i p) * f (select d T w ω i)) (iid uniform I) ∧
    (∫ ω, (Λ * ∑ p ∈ T i, w i p) * f (select d T w ω i) ∂iid uniform I) =
      ∑ p ∈ T i, Λ * w i p * f p := by
  let Z := ∑ p ∈ T i, w i p
  let g (u : ℝ) := (Λ*Z) * f (table d (T i) (w i) u)
  have hm : Measurable g := measurable_const.mul ((measurable_of_countable f).comp
    (pick_meas d (T i) (p:=fun _ j => w i j / Z) (fun _ => measurable_const) measurable_id))
  have hi : Integrable g uniform := by
    have h := pick_integral d (T i) (fun j => w i j / Z)
      (by rw [← sum_div]; exact div_self hz.ne') (fun j hj => div_nonneg (hw j hj) hz.le) f
    exact h.1.const_mul _
  have h : MeasurePreserving (fun x : I → ℝ => x i) (iid uniform I) uniform :=
    ⟨measurable_pi_apply i,eval_law uniform i⟩
  refine ⟨(h.integrable_comp hm.aestronglyMeasurable).mpr hi,?_⟩
  have he := integral_map (μ:=iid uniform I) h.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h.map_eq] at he
  exact he.symm.trans (table_integral d (T i) (w i) hz hw Λ f)

#print axioms select_meas
#print axioms select_mem
#print axioms select_integral
end Paper1Tail.Planar
end
