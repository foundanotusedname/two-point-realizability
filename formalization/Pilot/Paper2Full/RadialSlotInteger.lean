import Pilot.Paper2Full.RadialCounting
import Pilot.Paper2Full.RadialLimitCount

/-! Window counts of the listing limit are integer-valued, including
when multiple slots have the same position. Local finiteness alone
makes the set of indices in a bounded window finite. -/
open Set MeasureTheory Metric Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1900000
variable {d : ℕ}

theorem slot_window_integer {u : Listings d} (hl : IsLocallyFiniteMeasure (readListing u))
    {s : Set (Space d)} (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    ∃ n : ℕ, readListing u s = (n:ℝ≥0∞) := by
  let T := u ⁻¹' (OnePoint.some '' s)
  have ht : MeasurableSet T := T.to_countable.measurableSet
  have he : readListing u s = (Measure.count : Measure ℕ) T := by
    rw [readListing,Measure.sum_apply _ hs,Measure.count,Measure.sum_apply _ ht]
    apply tsum_congr
    intro i
    rw [slotMass_apply hs,Measure.dirac_apply' _ ht]
    have iffmem : i ∈ T ↔ u i ∈ OnePoint.some '' s := Iff.rfl
    simp only [indicator,iffmem,Pi.one_apply]
  obtain ⟨b,hb'⟩ := hb.subset_closedBall (0 : Space d)
  have hf : readListing u s < ∞ :=
    lt_of_le_of_lt (measure_mono hb') (isCompact_closedBall _ _).measure_lt_top
  rw [he] at hf ⊢
  have ht' := Measure.count_apply_lt_top.mp hf
  exact ⟨ht'.toFinset.card,Measure.count_apply_finite _ ht'⟩

theorem limit_window_integer {Q : Measure (Listings d)}
    (hl : ∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u))
    {s : Set (Space d)} (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    ∀ᵐ ξ ∂Q.map readListing, ∃ n : ℕ, ξ s = (n:ℝ≥0∞) := by
  rw [ae_map_iff (readListing_measurable d).aemeasurable (measurable_count_locus hs)]
  exact hl.mono fun _ h => slot_window_integer h hs hb

#print axioms slot_window_integer
#print axioms limit_window_integer
end Paper2.Selection
end
