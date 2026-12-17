import Pilot.Paper2Full.PeriodTemplate
import Pilot.Paper2Full.PeriodOrbit
import Pilot.Paper2Full.SaturationViews

/-!
# Equality of phase means in the saturation and template arguments

Rotating the translated point set gives the shift by the rotated period
basis. Genericity is used only to remove repeated particle labels.
-/

open Matrix Set MeasureTheory Paper2.Saturation
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000
variable {d m : ℕ} {k : Type} [Fintype k]

theorem copy_at_phase (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) (Q : Orientation (Fin d))
    (u y : Fin d → ℝ) :
    Q.val *ᵥ y ∈ copySet V Q.val ((Q.val * basis V) *ᵥ u) ↔ y ∈ Set.range (point V u) := by
  rw [point_image,← mulVec_mulVec]
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨x,hx,?_⟩
    have he' : Q.val *ᵥ (x + basis V *ᵥ u) = Q.val *ᵥ y := by
      rw [mulVec_add]
      exact he
    have h := congrArg (fun v => Q.valᵀ *ᵥ v) he'
    simpa only [mulVec_mulVec,Q.property,one_mulVec] using h
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(mulVec_add _ _ _).symm⟩

theorem phaseMean_eq_average [Nonempty (Fin d)] {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
    (hv : generic V) (Q : Orientation (Fin d)) (f : (k → Fin d → ℝ) → ℝ) (G : ℝ → ℝ) :
    phaseMean (fun X => G (observable f X)) V Q.val = average (rotated f Q) G V := by
  unfold phaseMean average
  apply integral_congr_ae
  refine ae_of_all _ fun u => congrArg G ?_
  rw [factorial_observable _ _ _ (point_injective hv u)]
  exact (observable_rotated Q f (copy_at_phase V Q u)).symm

theorem phaseMean_interval [Nonempty (Fin d)] {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
    (hv : generic V) (f : (k → Fin d → ℝ) → ℝ) (G : ℝ → ℝ) {a b : ℝ}
    (h : ∀ Q, average (rotated f Q) G V ∈ Icc a b)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : Rᵀ * R = 1) :
    phaseMean (fun X => G (observable f X)) V R ∈ Icc a b := by
  exact (phaseMean_eq_average hv ⟨R,hR⟩ f G).symm ▸ h ⟨R,hR⟩

#print axioms copy_at_phase
#print axioms phaseMean_eq_average
#print axioms phaseMean_interval

end Paper2.Period
