import Pilot.Paper2Full.RadialInvariantUpdate
import Pilot.Paper2Full.RadialShiftReference

/-! The family for extremal selection is the entire set of stationary
locally finite laws satisfying the specified bounded-window DLR identities.
No lower intensity or ergodicity constraint is built into this set. -/
open Set MeasureTheory Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2000000
variable {d : ℕ}

def stationaryFamily (z : ℝ≥0∞) (v : Space d → ℝ) : Set (Measure (Measure (Space d))) :=
  {P | IsProbabilityMeasure P ∧ (∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) ∧
    (∀ w : Space d, P.map (fun ξ => ξ.map (fun y => w+y)) = P) ∧
    ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples P id s (volume.restrict s) z (rateField v) (repulsion v)}

theorem family_condition [Nonempty (Fin d)] {z : ℝ≥0∞} {v : Space d → ℝ}
    {P : Measure (Measure (Space d))} (hp : P ∈ stationaryFamily z v)
    {A : Set (Measure (Space d))} (ha : MeasurableSet A) (h : P A ≠ 0)
    (hi : ∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' A =ᵐ[P] A) :
    eventLaw P A ∈ stationaryFamily z v := by
  haveI : IsProbabilityMeasure P := hp.1
  obtain ⟨hQ,he,hd⟩ := invariant_update hp.2.2.1 ha h hi volume hp.2.2.2
  refine ⟨hQ,?_,he,hd⟩
  exact Measure.ae_smul_measure (ae_restrict_of_ae hp.2.1) _

#print axioms stationaryFamily
#print axioms family_condition
end Paper2.Selection
end
