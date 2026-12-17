import Pilot.Paper1Tail.PlanarRotation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Normalized indicator of the open orbit tube, against six-dimensional
Lebesgue measure. Rotations preserve this probability distribution. -/
open Paper1Tail.Kernel MeasureTheory Metric Set
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
variable {ε : ℝ}

def triangles (ε : ℝ) : Measure Triangle := (volume (tube ε))⁻¹ • volume.restrict (tube ε)

def density (ε : ℝ) : Triangle → ℝ := (tube ε).indicator (fun _ => (volume.real (tube ε))⁻¹)

theorem tube_pos (he : 0 < ε) : 0 < volume (tube ε) :=
  (measure_ball_pos volume equilateral he).trans_le (measure_mono (tube_contains ε))

theorem tube_finite (he : 0 < ε) (hs : closedBall equilateral ε ⊆ {u | Good u}) :
    volume (tube ε) < ∞ := by
  have h : tube ε ⊆ ball (0:Triangle) 2 := by
    intro u hu
    rw [mem_ball,dist_pi_lt_iff (by norm_num : (0:ℝ)<2)]
    intro i
    have hi := (show Good u from tube_good he hs hu).2.2.1 i
    rw [Pi.zero_apply,dist_zero_right]
    linarith [hi.2]
  exact (measure_mono h).trans_lt measure_ball_lt_top

theorem triangles_prob (he : 0 < ε) (hs : closedBall equilateral ε ⊆ {u | Good u}) :
    IsProbabilityMeasure (triangles ε) := by
  constructor
  rw [triangles,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel (tube_pos he).ne' (tube_finite he hs).ne]

theorem triangles_integral (ε : ℝ) (f : Triangle → ℝ) :
    (∫ u, f u ∂triangles ε) = ∫ u, density ε u * f u := by
  have h (u : Triangle) : density ε u * f u =
      (tube ε).indicator (fun v => (volume.real (tube ε))⁻¹ * f v) u := by
    by_cases ht : u ∈ tube ε <;> simp [density,ht]
  simp_rw [h]
  rw [integral_indicator (tube_open ε).measurableSet,integral_const_mul,triangles,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rfl

theorem triangles_preserving (he : 0 < ε) {R : Orth} (h : Rotation R) :
    MeasurePreserving (turn R) (triangles ε) (triangles ε) := by
  have hp : MeasurePreserving (turn R) := volume_preserving_pi
    (f:=fun _ : Fin 3 => ⇑R) (fun _ => R.measurePreserving)
  have hr := hp.restrict_preimage (tube_open ε).measurableSet
  rw [tube_preimage he h] at hr
  exact hr.smul_measure _

#print axioms tube_pos
#print axioms tube_finite
#print axioms triangles_prob
#print axioms triangles_integral
#print axioms triangles_preserving
end Paper1Tail.Planar
end
