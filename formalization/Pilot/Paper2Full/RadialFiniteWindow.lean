import Pilot.Paper2Full.RadialGibbsUpdate
import Pilot.Paper2Full.RadialCover

/-! In every finite box the actual probability law, pushed to counting
measures, satisfies the Gibbs update for every measurable subwindow.
The particle number is not fixed and no void probability is prescribed. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3000000
variable {d : ℕ}

theorem measurable_count_locus {s : Set (Space d)} (hs : MeasurableSet s) :
    MeasurableSet {ξ : Measure (Space d) | ∃ n : ℕ, ξ s = (n:ℝ≥0∞)} := by
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun n => (Measure.measurable_coe hs) (measurableSet_singleton (n:ℝ≥0∞))

theorem particles_count (x : Box (Space d)) {s : Set (Space d)} (hs : MeasurableSet s) :
    particlesOf x s = (localN s x.2:ℝ≥0∞) := by
  simpa only [fromOrigin,sub_zero,particlesOf] using view_count 0 x hs

theorem finite_window_resamples (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {s : Set (Space d)} (hs : MeasurableSet s) :
    let P := (law μ z (fun _ => 1) (repulsion v)).map particlesOf
    IsProbabilityMeasure P ∧ Resamples P id s (μ.restrict s) z
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) (repulsion v) := by
  intro P
  obtain ⟨hk,_,bk⟩ := repulsion_data hv hr
  haveI : IsProbabilityMeasure (law μ z (fun _ => 1) (repulsion v)) :=
    law_probability μ measurable_const hk (partition_ne_top μ hz (fun _ => le_rfl) bk)
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_map (particlesOf_measurable d).aemeasurable
  refine ⟨inferInstance,radial_resamples P hs μ hv hr hz ?_ ?_ (fun _ hh => window_insert_law μ hz hv hr hs hh)⟩
  · unfold P
    rw [ae_map_iff (particlesOf_measurable d).aemeasurable (window_local_locus d)]
    exact ae_of_all _ fun x => fill_finite (η:=0) inferInstance x.2
  · unfold P
    rw [ae_map_iff (particlesOf_measurable d).aemeasurable (measurable_count_locus hs)]
    exact ae_of_all _ fun x => ⟨localN s x.2,particles_count x hs⟩

theorem finite_box_update {S s : Set (Space d)} (hs : MeasurableSet s) (hin : s ⊆ S)
    [IsFiniteMeasure (volume.restrict S)] {z : ℝ≥0∞} (hz : z ≠ ∞)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) :
    let P := (law (volume.restrict S) z (fun _ => 1) (repulsion v)).map particlesOf
    IsProbabilityMeasure P ∧ Resamples P id s (volume.restrict s) z
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) (repulsion v) := by
  simpa only [Measure.restrict_restrict_of_subset hin] using
    finite_window_resamples (volume.restrict S) hz hv hr hs

#print axioms measurable_count_locus
#print axioms particles_count
#print axioms finite_window_resamples
#print axioms finite_box_update
end Paper2.Selection
end
