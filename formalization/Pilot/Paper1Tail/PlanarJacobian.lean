import Pilot.Paper1Tail.PlanarLaw
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The six-dimensional radial substitution for three planar recipients.
The identity is valid for every bounded measurable test on the three
points, including the discontinuous product of two cell charges. -/
open MeasureTheory Set Metric Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar

def points (x : Plane) (r : ℝ) (u : Triangle) : Triangle := fun j => x + r • u j

def normalized (x : Plane) (r : ℝ) (y : Triangle) : Triangle := fun j => r⁻¹ • (y j - x)

theorem normalized_points (x : Plane) {r : ℝ} (hr : 0 < r) (u : Triangle) :
    normalized x r (points x r u) = u := by
  funext j
  rw [normalized,points,add_sub_cancel_left,inv_smul_smul₀ hr.ne']

theorem points_normalized (x : Plane) {r : ℝ} (hr : 0 < r) (u : Triangle) :
    points x r (normalized x r u) = u := by
  funext j
  rw [points,normalized,smul_inv_smul₀ hr.ne',add_sub_cancel]

theorem recipient_jacobian (x : Plane) {r : ℝ} (hr : 0 < r) (f : Triangle → ℝ) :
    (∫ y, f (normalized x r y)) = r^6 * ∫ u, f u := by
  let c : Triangle := fun _ => x
  have ht := integral_add_right_eq_self (μ:=volume) (fun y : Triangle => f (r⁻¹ • y)) (-c)
  have hd : Module.finrank ℝ Triangle = 6 := by
    unfold Triangle Plane
    rw [Module.finrank_pi_fintype]
    simp [finrank_euclideanSpace_fin]
  have h (y : Triangle) : normalized x r y = r⁻¹ • (y + -c) := by
    funext j
    simp only [normalized,c,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
  simp_rw [h]
  rw [ht,Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,hd,smul_eq_mul]

theorem recipient_density (ε : ℝ) (x : Plane) {r : ℝ} (hr : 0 < r) (f : Triangle → ℝ) :
    (∫ y, (r^9)⁻¹ * density ε (normalized x r y) * f y) =
      (r^3)⁻¹ * ∫ u, f (points x r u) ∂triangles ε := by
  let g (u : Triangle) := density ε u * f (points x r u)
  have he (y : Triangle) : (r^9)⁻¹ * density ε (normalized x r y) * f y =
      (r^9)⁻¹ * g (normalized x r y) := by
    unfold g
    rw [mul_assoc,points_normalized x hr]
  simp_rw [he]
  rw [integral_const_mul,recipient_jacobian x hr,triangles_integral]
  change (r^9)⁻¹ * (r^6 * ∫ u, g u) = (r^3)⁻¹ * ∫ u, g u
  field_simp
  ring

#print axioms normalized_points
#print axioms points_normalized
#print axioms recipient_jacobian
#print axioms recipient_density
end Paper1Tail.Planar
end
