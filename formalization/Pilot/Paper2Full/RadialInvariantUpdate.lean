import Pilot.Paper2Full.RadialExteriorApprox
import Pilot.Paper2Full.RadialExteriorCondition
import Pilot.Paper2Full.RadialInvariantSplit

/-! A translation-invariant splitting of a stationary Gibbs law keeps
all bounded Borel resampling laws simultaneously. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem invariant_update {P : Measure (Measure E)} [IsProbabilityMeasure P]
    (hp : ∀ w : E, P.map (fun ξ => ξ.map (fun z => w+z)) = P)
    {A : Set (Measure E)} (ha : MeasurableSet A) (h : P A ≠ 0)
    (hi : ∀ w : E, (fun ξ : Measure E => ξ.map (fun z => w+z)) ⁻¹' A =ᵐ[P] A)
    (μ : Measure E) [SigmaFinite μ] {z : ℝ≥0∞}
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hd : ∀ s : Set E, MeasurableSet s → Bornology.IsBounded s →
      Resamples P id s (μ.restrict s) z U K) :
    IsProbabilityMeasure (eventLaw P A) ∧
    (∀ w : E, (eventLaw P A).map (fun ξ => ξ.map (fun y => w+y)) = eventLaw P A) ∧
    ∀ s : Set E, MeasurableSet s → Bornology.IsBounded s →
      Resamples (eventLaw P A) id s (μ.restrict s) z U K := by
  refine ⟨event_probability h,fun w => event_stationary
    (Measure.measurable_map _ (measurable_const.add measurable_id)) (hp w) ha (hi w),?_⟩
  intro s hs hb
  obtain ⟨B,hB,he⟩ := invariant_exterior hp ha hi hb
  exact (condition_exterior_update measurable_id μ hs (hd s hs hb) h hB he).2

#print axioms invariant_update
end Paper2.Selection
end
