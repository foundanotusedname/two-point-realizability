import Pilot.Paper2Full.RadialDLRClosed
import Pilot.Paper2Full.RadialSlotInteger

/-! A weak limit on listings keeps all bounded-window laws at fixed
potential and activity. The input laws are only assumed to satisfy
resampling, with a uniform local fourth moment on each compact set. -/
open Set Metric MeasureTheory Filter Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
open scoped Classical Topology ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3600000
variable {d : ℕ}

theorem dlr_limit_update (P : ℕ → Measure (Measure (Space d)))
    [∀ n, IsProbabilityMeasure (P n)] (Q : Measure (Listings d)) [IsProbabilityMeasure Q]
    (hl : ∀ n, ∀ᵐ ξ ∂P n, IsLocallyFiniteMeasure ξ)
    (hl' : ∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u))
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hc : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y)
    (hd : ∀ n, ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (P n) id s (volume.restrict s) z (rateField v) (repulsion v))
    (hm : ∀ K : Set (Space d), IsCompact K → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ K)^4 ∂P n) ≤ M)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q.map readListing))) :
    ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (Q.map readListing) id s (volume.restrict s) z (rateField v) (repulsion v) := by
  haveI : IsProbabilityMeasure (Q.map readListing) :=
    isProbabilityMeasure_map (readListing_measurable d).aemeasurable
  have hq : ∀ᵐ ξ ∂Q.map readListing, IsLocallyFiniteMeasure ξ :=
    (ae_map_iff (readListing_measurable d).aemeasurable (window_local_locus d)).mpr hl'
  intro s hs hb
  obtain ⟨r,hsub⟩ := hb.subset_closedBall (0 : Space d)
  haveI : IsFiniteMeasure (volume.restrict s) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall _ _).measure_lt_top
  exact radial_resamples (Q.map readListing) hs volume hv hr hz hq
    (limit_window_integer hl' hs hb) (dlr_closed_insertion P (Q.map readListing) hl hq
      hz hv hr hc hn hd hm hw hs hb)

#print axioms dlr_limit_update
end Paper2.Selection
end
