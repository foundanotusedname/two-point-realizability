import Pilot.Paper2Full.PeriodPhaseMean
import Pilot.Paper2Full.SaturationFactorial

/-!
# Attainment of extrema by individual template orientations

The compact-orbit theorem is expressed here in terms of the rotated
kernel and phase average used by the diagonal selection argument.
-/

open Set Matrix MeasureTheory Paper2.Saturation
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2200000
variable {d m : ℕ} {k : Type} [Fintype k] [Nonempty (Fin d)]
  {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

theorem test_phase_extrema (hv : generic V)
    {f : (k → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {G : ℝ → ℝ} (hG : Continuous G) :
    ∃ A B : Orientation (Fin d), ∀ Q : Orientation (Fin d),
      average (rotated f Q) G V ∈ Icc (average (rotated f A) G V) (average (rotated f B) G V) := by
  obtain ⟨A,hA,B,hB,h⟩ := phase_extrema (V := V) (F := fun X => G (observable f X))
    (hG.comp_continuousOn (continuous_orbit_factorial hv hf hs))
  refine ⟨⟨A,hA⟩,⟨B,hB⟩,?_⟩
  intro Q
  rw [← phaseMean_eq_average hv Q f G,← phaseMean_eq_average hv ⟨A,hA⟩ f G,
    ← phaseMean_eq_average hv ⟨B,hB⟩ f G]
  exact h Q.val Q.property

#print axioms test_phase_extrema

end Paper2.Period
