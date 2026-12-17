import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! A common closed set gives one bounded continuous test for the limit
and every approximating law. Only the exceptional mass is paid in the
expectation estimate. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [NormalSpace X]

theorem extend_bounded_test {K : Set X} (hK : IsClosed K) {F : X → ℝ}
    (hf : Continuous (fun x : K => F x.val)) {B : ℝ} (hb : 0 ≤ B) (hF : ∀ x, |F x| ≤ B) :
    ∃ G : X → ℝ, Continuous G ∧ (∀ x, |G x| ≤ B) ∧ EqOn F G K := by
  let f : C(↥K, ℝ) := ⟨fun x => F x.val,hf⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hK f
  refine ⟨fun x => max (-B) (min B (g x)),continuous_const.max
    (continuous_const.min g.continuous),?_,?_⟩
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  intro x hx
  have he : g x = F x := DFunLike.congr_fun hg (⟨x,hx⟩ : K)
  obtain ⟨hl,hu⟩ := abs_le.mp (hF x)
  change F x = max (-B) (min B (g x))
  rw [he,min_eq_right hu,max_eq_right hl]

omit [TopologicalSpace X] [NormalSpace X] in
theorem expectation_change [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {K : Set X} (hk : MeasurableSet K) {F G : X → ℝ} (hf : Measurable F) (hg : Measurable G)
    {B : ℝ} (hb : ∀ x, |F x| ≤ B) (hc : ∀ x, |G x| ≤ B) (he : EqOn F G K) :
    dist (∫ x, F x ∂P) (∫ x, G x ∂P) ≤ 2*B*(P Kᶜ).toReal := by
  have hi : Integrable F P := (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hj : Integrable G P := (integrable_const B).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hc x)
  have eq : (fun x => F x - G x) = Kᶜ.indicator (fun x => F x - G x) := by
    funext x
    by_cases h : x ∈ K
    · simp [h,he h]
    · simp [h]
  rw [dist_eq_norm, ← integral_sub hi hj,eq,integral_indicator hk.compl]
  refine norm_setIntegral_le_of_norm_le_const (μ:=P) (C:=2*B)
    (f:=fun x => F x - G x) (measure_lt_top _ _) ?_
  intro x _
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact add_le_add (hb x) (hc x)

#print axioms extend_bounded_test
#print axioms expectation_change
end Paper2.Selection
end
