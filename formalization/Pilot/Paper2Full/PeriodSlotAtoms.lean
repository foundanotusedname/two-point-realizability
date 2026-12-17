import Pilot.Paper2Full.RadialRead
import Pilot.Paper3Full.PoissonCounting

/-! A listing whose finite positions have unique indices reads as a simple counting measure. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.Selection
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2200000
variable {d : ℕ}

theorem simple_of_unique_slots (u : Listings d)
    (hu : ∀ (x : Space d) (i j : ℕ), u i = OnePoint.some x → u j = OnePoint.some x → i = j) :
    ∃ S : Set (Space d), S.Countable ∧ readListing u = Measure.count.restrict S := by
  let S : Set (Space d) := OnePoint.some ⁻¹' range u
  have hs : S.Countable := (countable_range u).preimage OnePoint.coe_injective
  have hz : readListing u Sᶜ = 0 := by
    rw [readListing,Measure.sum_apply _ hs.measurableSet.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    rw [slotMass_apply hs.measurableSet.compl,indicator_of_not_mem]
    rintro ⟨x,hx,he⟩
    exact hx ⟨i,he.symm⟩
  have h01 (x : Space d) : readListing u {x} = 0 ∨ readListing u {x} = 1 := by
    by_cases hx : x ∈ S
    · right
      obtain ⟨i,hi⟩ := hx
      rw [readListing,Measure.sum_apply _ (measurableSet_singleton x),tsum_eq_single i]
      · simp [hi,slotMass]
      intro j hj
      rw [slotMass_apply (measurableSet_singleton x),indicator_of_not_mem]
      rintro ⟨y,hy,he⟩
      rw [mem_singleton_iff] at hy
      subst y
      exact hj (hu x j i he.symm hi)
    · left
      exact measure_mono_null (singleton_subset_iff.mpr hx) hz
  obtain ⟨hc,he⟩ := countable_measure_atoms (readListing u) hs hz h01
  exact ⟨_,hc,he⟩

#print axioms simple_of_unique_slots
end Paper2.Period
