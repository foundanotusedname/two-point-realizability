import Pilot.Paper2Full.RadialExteriorSum

/-! A measurable test of the exterior may be carried through a Gibbs
update. This proves the conditional law identity from its integrated
version, without any regularity assumption on the exterior event. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]

theorem exterior_average (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    (z : ℝ≥0∞) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (H : Measure E → ℝ≥0∞) (B : Set (Measure E)) (ξ : Measure E) :
    let η := ξ.restrict sᶜ
    average (μ.restrict s) z u K
      (fun _ x => B.indicator (fun _ => H (fill η x)) ((fill η x).restrict sᶜ)) =
    B.indicator (fun _ => average (μ.restrict s) z u K (fun _ x => H (fill η x))) η := by
  intro η
  have he : η.restrict sᶜ = η := by
    unfold η
    rw [Measure.restrict_restrict hs.compl,inter_self]
  by_cases hb : η ∈ B
  · rw [indicator_of_mem hb]
    unfold Paper2.FiniteGNZ.average
    apply congrArg (fun v => (partition (μ.restrict s) z u K)⁻¹ * v)
    apply tsum_congr
    intro n
    apply congrArg (fun v => coeff z n * v)
    apply lintegral_congr_ae
    filter_upwards [fill_exterior_ae μ hs η n] with x hx
    rw [hx,he,indicator_of_mem hb]
  · rw [indicator_of_not_mem hb]
    have hz (n : ℕ) : (∫⁻ x, weight u K x * B.indicator (fun _ => H (fill η x))
        ((fill η x).restrict sᶜ) ∂tuples (μ.restrict s) n) = 0 := by
      refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero
      filter_upwards [fill_exterior_ae μ hs η n] with x hx
      rw [hx,he,indicator_of_not_mem hb,mul_zero]
    simp only [Paper2.FiniteGNZ.average,hz,mul_zero,tsum_zero]

theorem exterior_conditional {P : Measure Ω} {Z : Ω → Measure E} (hZ : Measurable Z)
    (μ : Measure E) [SigmaFinite μ] {s : Set E} (hs : MeasurableSet s)
    {z : ℝ≥0∞} {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hd : Resamples P Z s (μ.restrict s) z U K)
    {B : Set (Measure E)} (hB : MeasurableSet B) {H : Measure E → ℝ≥0∞} (hH : Measurable H) :
    let A := {ω | (Z ω).restrict sᶜ ∈ B}
    (∫⁻ ω in A, H (Z ω) ∂P) = ∫⁻ ω in A,
      average (μ.restrict s) z (U ((Z ω).restrict sᶜ)) K
        (fun _ x => H (fill ((Z ω).restrict sᶜ) x)) ∂P := by
  intro A
  have ha : MeasurableSet A := ((exterior_map_meas hs).comp hZ) hB
  let D := {ξ : Measure E | ξ.restrict sᶜ ∈ B}
  have hD : MeasurableSet D := exterior_map_meas hs hB
  rw [← lintegral_indicator ha,← lintegral_indicator ha]
  refine Eq.trans ?_ ((hd.2 _ (hH.indicator hD)).trans ?_)
  · apply lintegral_congr
    intro ω
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h,indicator_of_mem (show Z ω ∈ D from h)]
    · rw [indicator_of_not_mem h,indicator_of_not_mem (show Z ω ∉ D from h)]
  · apply lintegral_congr
    intro ω
    refine Eq.trans ?_ ((exterior_average μ hs z (U ((Z ω).restrict sᶜ)) K H B (Z ω)).trans ?_)
    · apply congrArg (Paper2.FiniteGNZ.average (μ.restrict s) z (U ((Z ω).restrict sᶜ)) K)
      funext n x
      by_cases hx : fill ((Z ω).restrict sᶜ) x ∈ D
      · rw [indicator_of_mem hx,indicator_of_mem (show (fill ((Z ω).restrict sᶜ) x).restrict sᶜ ∈ B from hx)]
      · rw [indicator_of_not_mem hx,indicator_of_not_mem (show (fill ((Z ω).restrict sᶜ) x).restrict sᶜ ∉ B from hx)]
    · by_cases h : ω ∈ A
      · rw [indicator_of_mem h,indicator_of_mem (show (Z ω).restrict sᶜ ∈ B from h)]
      · rw [indicator_of_not_mem h,indicator_of_not_mem (show (Z ω).restrict sᶜ ∉ B from h)]

#print axioms exterior_average
#print axioms exterior_conditional
end Paper2.Selection
end
