import Pilot.Paper2Full.RadialRead
import Pilot.Paper2Full.VagueLaw

/-! On a closed set with the prescribed coordinate tail, every compactly
supported continuous statistic reduces to a fixed finite sum. This also
allows particles to escape to infinity or coincide at a finite point. -/
open Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.WindowGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2200000
variable {d : ℕ}

theorem slot_integral {f : Space d → ℝ} (hf : Continuous f) (t : OnePoint (Space d)) :
    (∫ x, f x ∂slotMass t) = atSlot f t := by
  induction t using OnePoint.rec with
  | infty => simp [slotMass,atSlot]
  | coe x =>
    change (∫ y, f y ∂Measure.dirac x) = f x
    exact integral_dirac' f x hf.stronglyMeasurable

theorem compact_in_count_ball {K : Set (Space d)} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ ball 0 ((n:ℝ)+1) := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:Space d)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  exact ⟨n,hR.trans (closedBall_subset_ball (by linarith))⟩

theorem finite_statistic {L : ℕ → ℕ} {u : Listings d} (hu : u ∈ safeListings d L)
    {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {k : ℕ} (hk : tsupport f ⊆ ball 0 ((k:ℝ)+1)) :
    (∫ x, f x ∂readListing u) = ∑ i ∈ Finset.range (L k), atSlot f (u i) := by
  haveI := read_locally_finite hu
  have hi : Integrable f (readListing u) := hf.integrable_of_hasCompactSupport hc
  rw [readListing,integral_sum_measure hi]
  simp_rw [slot_integral hf]
  apply tsum_eq_sum
  intro i hi'
  have h := hu k i (le_of_not_gt (fun h => hi' (Finset.mem_range.mpr h)))
  generalize u i = t at h ⊢
  induction t using OnePoint.rec with
  | infty => rfl
  | coe x =>
    change f x = 0
    by_contra hne
    exact h ⟨x,hk (subset_tsupport _ hne),rfl⟩

theorem continuous_read_safe (d : ℕ) (L : ℕ → ℕ) :
    Continuous (fun u : safeListings d L => localize (readListing u.val)) := by
  have he : Topology.IsInducing (signedCoordinates (d:=d)) := ⟨rfl⟩
  apply he.continuous_iff.mpr
  apply continuous_pi
  intro f
  obtain ⟨k,hk⟩ := compact_in_count_ball (K:=tsupport f.val) f.property.2
  have ht : (fun u : safeListings d L => signedCoordinates (localize (readListing u.val)) f) =
      fun u => ∑ i ∈ Finset.range (L k), atSlot f.val (u.val i) := by
    funext u
    rw [signedCoordinates,localize_val (read_locally_finite u.property)]
    exact finite_statistic u.property f.property.1 f.property.2 hk
  change Continuous (fun u : safeListings d L => signedCoordinates (localize (readListing u.val)) f)
  rw [ht]
  exact continuous_finset_sum _ fun i _ => (atSlot_continuous f.property.1 f.property.2).comp
    ((continuous_apply i).comp continuous_subtype_val)

theorem compact_count_locus (d : ℕ) (L : ℕ → ℕ) :
    IsCompact (range (fun u : safeListings d L => localize (readListing u.val))) := by
  letI : CompactSpace (safeListings d L) := isCompact_iff_compactSpace.mp (safe_closed d L).isCompact
  exact isCompact_range (continuous_read_safe d L)

#print axioms slot_integral
#print axioms compact_in_count_ball
#print axioms finite_statistic
#print axioms continuous_read_safe
#print axioms compact_count_locus
end Paper2.Selection
end
