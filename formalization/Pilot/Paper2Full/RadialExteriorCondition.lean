import Pilot.Paper2Full.RadialExteriorEvent

/-! Restricting a Gibbs law to an event measurable from outside the
window preserves that window update. Equality of events is only required
modulo the law. No independence of translated events is used. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2000000
variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]

theorem restrict_exterior_update {P : Measure Ω} {Z : Ω → Measure E} (hZ : Measurable Z)
    (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    {z : ℝ≥0∞} {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hd : Resamples P Z s (μ.restrict s) z U K)
    {A : Set Ω} {B : Set (Measure E)} (hb : MeasurableSet B)
    (he : A =ᵐ[P] {ω | (Z ω).restrict sᶜ ∈ B}) :
    Resamples (P.restrict A) Z s (μ.restrict s) z U K := by
  rw [Measure.restrict_congr_set he]
  refine ⟨ae_restrict_of_ae hd.1,?_⟩
  exact fun _ hh => exterior_conditional hZ μ hs hd hb hh

theorem scale_resampling {P : Measure Ω} {Z : Ω → Measure E} {μ : Measure E}
    {s : Set E} {z : ℝ≥0∞} {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hd : Resamples P Z s μ z U K) (c : ℝ≥0∞) : Resamples (c • P) Z s μ z U K := by
  refine ⟨?_,?_⟩
  · exact Measure.ae_smul_measure hd.1 c
  · intro H hh
    rw [lintegral_smul_measure,lintegral_smul_measure,hd.2 H hh]

theorem condition_exterior_update {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Measure E} (hZ : Measurable Z) (μ : Measure E) [SigmaFinite μ]
    {s : Set E} (hs : MeasurableSet s) {z : ℝ≥0∞} {U : Measure E → E → ℝ≥0∞}
    {K : E → E → ℝ≥0∞} (hd : Resamples P Z s (μ.restrict s) z U K)
    {A : Set Ω} (ha : P A ≠ 0) {B : Set (Measure E)} (hb : MeasurableSet B)
    (he : A =ᵐ[P] {ω | (Z ω).restrict sᶜ ∈ B}) :
    let Q := (P A)⁻¹ • P.restrict A
    IsProbabilityMeasure Q ∧ Resamples Q Z s (μ.restrict s) z U K := by
  intro Q
  refine ⟨?_,scale_resampling (restrict_exterior_update hZ μ hs hd hb he) _⟩
  constructor
  unfold Q
  rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel ha (measure_ne_top _ _)]

#print axioms restrict_exterior_update
#print axioms scale_resampling
#print axioms condition_exterior_update
end Paper2.Selection
end
