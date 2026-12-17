import Pilot.Paper2Full.SaturationExpectation
import Pilot.Paper2Full.SaturationContinuity

/-! Orientation bounds at saturation for arbitrary factorial order. -/
open Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology Classical
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 2200000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {k : Type} [Fintype k]

theorem saturation_factorial [Nonempty (Fin d)] [Nonempty (Fin m)] (hv : generic V)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Fin d → ℝ)}
    (hZ : Measurable (fun ω => Measure.count.restrict (X ω)))
    (hs : ∀ v : Fin d → ℝ, P.map (fun ω => (Measure.count.restrict (X ω)).map (v + ·)) =
      P.map (fun ω => Measure.count.restrict (X ω)))
    (hsupp : ∀ᵐ ω ∂P, supported V (X ω))
    (he : intensity P (fun ω => Measure.count.restrict (X ω)) = density V)
    {f : (k → Fin d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun ω => observable f (X ω)) P ∧ ∃ A ∈ rotations d, ∃ B ∈ rotations d,
      (∀ Q ∈ rotations d, phaseMean (observable f) V Q ∈
        Icc (phaseMean (observable f) V A) (phaseMean (observable f) V B)) ∧
      (∫ ω, observable f (X ω) ∂P) ∈
        Icc (phaseMean (observable f) V A) (phaseMean (observable f) V B) :=
  saturation_expectation hv hZ hs hsupp he _ (continuous_orbit_factorial hv hf hfc)

#print axioms saturation_factorial
end Paper2.Saturation
end
