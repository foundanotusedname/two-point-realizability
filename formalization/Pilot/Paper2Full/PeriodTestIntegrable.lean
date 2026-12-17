import Pilot.Paper2Full.PeriodCover
import Pilot.Paper2Full.PeriodEnvelope
import Pilot.Paper2Full.PeriodFinish
import Pilot.Paper2Full.PeriodSeries

/-! Local square counts suffice for the first and second factorial tests. -/
open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 4000000
variable {d Ω : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [DecidableEq d] in
theorem test_integrable {k : ℕ} (hk : k ≤ 2) (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (hi : ∀ r, 0 < r → Integrable (fun x => massAt X hx r x ^ 2) μ)
    (f : (Fin k → d → ℝ) → ℝ) (hf : Continuous f) (hs : HasCompactSupport f)
    (hm : Measurable (fun x => observable f (X x))) :
    Integrable (fun x => observable f (X x)) μ := by
  obtain ⟨r,hr,hw,hc⟩ := common_bounds (n := fun _ : Unit => k) (fun _ => f)
    (fun _ => hf) (fun _ => hs)
  have hu := usual_transform f id (Or.inl rfl)
  apply ((integrable_const (1 + r)).add ((hi r hr).const_mul r)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact transformed_bound _ (hx x _ (compact_window r)) (by simpa using hk)
    (hw ()) hr.le (hc ()) id hu.2.1 hu.2.2 le_rfl

#print axioms test_integrable
end Paper2.Period
