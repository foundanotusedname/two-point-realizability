import Pilot.Paper2Full.RadialSlots
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Recover a counting measure by summing Dirac masses. A coordinate at
infinity contributes zero mass. The inverse preserves all multiplicities. -/
open Set MeasureTheory Metric Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2000000
variable {d : ℕ}

def slotMass : OnePoint (Space d) → Measure (Space d)
  | OnePoint.infty => 0
  | OnePoint.some x => Measure.dirac x

def readListing (u : Listings d) : Measure (Space d) :=
  Measure.sum (fun i => slotMass (u i))

theorem slotMass_apply {B : Set (Space d)} (hb : MeasurableSet B) (z : OnePoint (Space d)) :
    slotMass z B = (OnePoint.some '' B).indicator (fun _ => (1:ℝ≥0∞)) z := by
  induction z using OnePoint.rec with
  | infty => exact (indicator_of_not_mem OnePoint.infty_not_mem_image_coe _).symm
  | coe x =>
    change Measure.dirac x B = _
    rw [Measure.dirac_apply' _ hb]
    have he : OnePoint.some x ∈ OnePoint.some '' B ↔ x ∈ B :=
      by
        constructor
        · rintro ⟨y,hy,he⟩
          exact (OnePoint.coe_injective he : y = x) ▸ hy
        · exact fun h => ⟨x,h,rfl⟩
    simp only [indicator,he,Pi.one_apply]

theorem readListing_measurable (d : ℕ) : Measurable (readListing (d:=d)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have hi : MeasurableSet (OnePoint.some '' B) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image' hB
  simp only [readListing,Measure.sum_apply _ hB,slotMass_apply hB]
  exact Measurable.ennreal_tsum fun i => (measurable_const.indicator hi).comp (measurable_pi_apply i)

theorem read_slots (x : Box (Space d)) : readListing (slots x) = fill 0 x.2 := by
  rcases x with ⟨n,x⟩
  ext B hb
  rw [readListing,Measure.sum_apply _ hb,fill,zero_add,Measure.finset_sum_apply]
  rw [tsum_eq_sum (s:=Finset.range n)]
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [slots,dif_pos (Fin.isLt _),slotMass]
    exact Equiv.sum_comp (radialPerm (fun j => ‖x j‖)) (fun i => Measure.dirac (x i) B)
  · intro i hi
    have h : ¬ i < n := by simpa only [Finset.mem_range] using hi
    simp [slots,h,slotMass]

theorem tail_ball (u : Listings d) (L : ℕ → ℕ) (hu : u ∈ safeListings d L) (k : ℕ) :
    readListing u (ball 0 ((k:ℝ)+1)) ≤ (L k:ℝ≥0∞) := by
  rw [readListing,Measure.sum_apply _ measurableSet_ball,tsum_eq_sum (s:=Finset.range (L k))]
  · calc
      _ ≤ ∑ _i ∈ Finset.range (L k), (1:ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro i _
        rw [slotMass_apply measurableSet_ball]
        by_cases h : u i ∈ OnePoint.some '' ball (0:Space d) ((k:ℝ)+1) <;> simp [h]
      _ = _ := by simp
  · intro i hi
    rw [slotMass_apply measurableSet_ball,indicator_of_not_mem (hu k i
      (le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))))]

theorem read_locally_finite {u : Listings d} {L : ℕ → ℕ} (hu : u ∈ safeListings d L) :
    IsLocallyFiniteMeasure (readListing u) := by
  constructor
  intro x
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ ball (0 : Space d) ((k:ℝ)+1) := by rw [mem_ball,dist_zero_right]; linarith
  exact ⟨_,isOpen_ball.mem_nhds hx,lt_of_le_of_lt (tail_ball u L hu k) (ENNReal.natCast_lt_top _)⟩

#print axioms slotMass_apply
#print axioms readListing_measurable
#print axioms read_slots
#print axioms tail_ball
#print axioms read_locally_finite
end Paper2.Selection
end
