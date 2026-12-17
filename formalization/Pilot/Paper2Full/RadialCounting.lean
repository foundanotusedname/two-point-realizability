import Pilot.Paper2Full.RadialRead
import Pilot.Paper2Full.ParticlePairs

/-! The finite coordinates form a countable support with at least one
particle at each occupied point, including when several slots coincide. -/
open Set MeasureTheory Paper3.PoissonMarked Paper2.Particles
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {d : ℕ}

def occupied (u : Listings d) : Set (Space d) := OnePoint.some ⁻¹' range u

theorem occupied_countable (u : Listings d) : (occupied u).Countable :=
  (countable_range u).preimage OnePoint.coe_injective

theorem read_counting (u : Listings d) : counting (readListing u) := by
  have hc := occupied_countable u
  refine ⟨occupied u,hc,?_,?_⟩
  · ext B hB
    rw [Measure.restrict_apply hB, readListing, Measure.sum_apply _ (hB.inter hc.measurableSet),
      Measure.sum_apply _ hB]
    apply tsum_congr
    intro i
    rw [slotMass_apply (hB.inter hc.measurableSet),slotMass_apply hB]
    have he : u i ∈ OnePoint.some '' (B ∩ occupied u) ↔ u i ∈ OnePoint.some '' B := by
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨x,hx.1,h⟩
      · rintro ⟨x,hx,h⟩
        exact ⟨x,⟨hx,⟨i,h.symm⟩⟩,h⟩
    simp only [indicator,he]
  · rintro x ⟨i,hi⟩
    rw [readListing,Measure.sum_apply _ (measurableSet_singleton x)]
    refine le_trans ?_ (ENNReal.le_tsum (f:=fun j => slotMass (u j) {x}) i)
    have hx : u i ∈ OnePoint.some '' ({x} : Set (Space d)) := ⟨x,rfl,hi.symm⟩
    rw [slotMass_apply (measurableSet_singleton x),indicator_of_mem hx]

theorem simple_from_diagonal {u : Listings d}
    (h : (∫⁻ x, readListing u {x} - 1 ∂readListing u) = 0) :
    ∃ S : Set (Space d), S.Countable ∧ readListing u = Measure.count.restrict S :=
  no_multiplicity (read_counting u) h

#print axioms occupied_countable
#print axioms read_counting
#print axioms simple_from_diagonal
end Paper2.Selection
end
