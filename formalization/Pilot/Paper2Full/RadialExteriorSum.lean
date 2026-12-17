import Pilot.Paper2Full.RadialSectorExpansion
import Pilot.Paper2Full.RadialJanossyUnique
import Pilot.Paper2Full.RadialEmptyNormalize

/-! A tuple sampled in the window does not change the exterior. Summing
all particle counts gives the grand canonical weight of every exterior
test against the original law on the empty-window event. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2800000
variable {E : Type} [MeasurableSpace E]

theorem exterior_map_meas {s : Set E} (hs : MeasurableSet s) :
    Measurable (fun η : Measure E => η.restrict sᶜ) := by
  refine Measure.measurable_of_measurable_coe _ fun B hb => ?_
  simp_rw [Measure.restrict_apply hb]
  exact Measure.measurable_coe (hb.inter hs.compl)

theorem fill_exterior_ae (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    (η : Measure E) (n : ℕ) :
    ∀ᵐ x ∂tuples (μ.restrict s) n, (fill η x).restrict sᶜ = η.restrict sᶜ := by
  have hi (i : Fin n) : ∀ᵐ x ∂tuples (μ.restrict s) n, x i ∈ s :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ.restrict s) (i:=i)).eventually (ae_restrict_mem hs)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  rw [fill,Measure.restrict_add]
  have he : (∑ i, Measure.dirac (x i)) sᶜ = 0 := by
    rw [Measure.finset_sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Measure.dirac_apply' _ hs.compl,indicator_of_not_mem (show x i ∉ sᶜ from fun h => h (hx i))]
  rw [Measure.restrict_eq_zero.mpr he,add_zero]

def fullWeight (μ : Measure E) [SigmaFinite μ] (z : ℝ≥0∞) (U : Measure E → E → ℝ≥0∞)
    (K : E → E → ℝ≥0∞) (H : Measure E → ℝ≥0∞) (η : Measure E) :=
  ∑' n, coeff z n * weightedTest μ U K n H η

theorem fullWeight_meas (μ : Measure E) [SigmaFinite μ] (z : ℝ≥0∞)
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    Measurable (fullWeight μ z U K H) :=
  Measurable.ennreal_tsum fun n => measurable_const.mul (weightedTest_meas μ hm hk n hh)

theorem fullWeight_exterior (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    (z : ℝ≥0∞) {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    (G : Measure E → ℝ≥0∞) (η : Measure E) :
    fullWeight (μ.restrict s) z U K (fun ξ => G (ξ.restrict sᶜ)) η =
      partition (μ.restrict s) z (U η) K * G (η.restrict sᶜ) := by
  rw [fullWeight,partition,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  rw [mul_assoc]
  apply congrArg (fun r => coeff z n * r)
  have hη : Measurable (U η) := hm.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_mul_const _ (weight_meas hη hk n)]
  apply lintegral_congr_ae
  filter_upwards [fill_exterior_ae μ hs η n] with x hx
  rw [hx]

theorem sum_expansion (P : Measure (Measure E)) [IsFiniteMeasure P]
    {s : Set E} (hs : MeasurableSet s) (μ : Measure E) [SigmaFinite μ]
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    (hsym : ∀ a b, K a b = K b a)
    (hu : ∀ (η : Measure E) (k : ℕ) (x : Fin k → E) a, U (fill η x) a = insertion (U η) K a x)
    {z : ℝ≥0∞} (hz : z ≠ ∞) (hp : ∀ᵐ ξ ∂P, ∃ n : ℕ, ξ s = (n:ℝ≥0∞))
    (h : ∀ G : Measure E → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, z * U ξ a * G (ξ + Measure.dirac a) ∂P ∂μ)
    {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ ξ, H ξ ∂P) = ∫⁻ ξ, sector s 0 (fullWeight (μ.restrict s) z U K H) ξ ∂P := by
  have he : MeasurableSet {η : Measure E | η s = 0} :=
    (Measure.measurable_coe hs) (measurableSet_singleton 0)
  have h0 (F : Measure E → ℝ≥0∞) : sector s 0 F = {η : Measure E | η s = 0}.indicator F := by
    funext ξ
    by_cases hx : ξ s = 0
    · rw [indicator_of_mem (show ξ ∈ {η : Measure E | η s = 0} from hx)]
      simp [sector,hx]
    · rw [indicator_of_not_mem (show ξ ∉ {η : Measure E | η s = 0} from hx)]
      simp [sector,hx]
  have hw (n : ℕ) := weightedTest_meas (μ.restrict s) hm hk n hh
  rw [sector_sum P hs hp hh,h0,lintegral_indicator he]
  unfold fullWeight
  rw [lintegral_tsum (fun n => (measurable_const.mul (hw n)).aemeasurable)]
  apply tsum_congr
  intro n
  rw [lintegral_const_mul _ (hw n)]
  exact sector_expansion P hs μ hm hk hsym hu hz h n hh

#print axioms exterior_map_meas
#print axioms fill_exterior_ae
#print axioms fullWeight_meas
#print axioms fullWeight_exterior
#print axioms sum_expansion
end Paper2.Selection
end
