import Pilot.Paper1Tail.PlanarEnergy
import Pilot.Paper1Tail.PlanarLaw

/-! Action of the averaged signed kernel on bounded cell tests.
The same definition covers the total mass and the cell-pair form. -/
open MeasureTheory Set Paper1Tail.Kernel Metric
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
open Classical in
def template (u : Triangle) : Template := if h : Good u then templateOf u h else templateOf equilateral equilateral_good

theorem inv_cube_int {S : ℝ} (hs : 0 < S) : IntegrableOn (fun r : ℝ => (r^3)⁻¹) (Ioi S) := by
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hs).congr_fun _ measurableSet_Ioi
  intro x hx
  change x^(-3:ℝ) = (x^3)⁻¹
  rw [Real.rpow_neg (hs.trans hx).le]
  exact congrArg Inv.inv (Real.rpow_natCast x 3)

theorem inv_cube_total {S : ℝ} (hs : 0 < S) : (∫ r in Ioi S, (r^3)⁻¹) = 1/(2*S^2) := by
  let t := template equilateral
  have h := t.variation S hs
  have he : ∑ i, ∑ j, |t.q i * t.q j| = 4 := by
    simp only [abs_mul,← Finset.mul_sum,← Finset.sum_mul,t.absolute_mass]
    norm_num
  rw [he,integral_mul_const] at h
  rw [show 1/(2*S^2) = 2/S^2/4 by ring]
  linarith

def action (ε S : ℝ) (f : Plane → ℝ) := ∫ u, (template u).test S f ∂triangles ε

def H (ε S : ℝ) (E F : Set Plane) := action ε S (overlap E F)

theorem action_mass (ε S : ℝ) : action ε S (fun _ => 1) = 0 := by
  simp [action,Template.total_mass]

theorem action_bound {ε S M : ℝ} (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) {f : Plane → ℝ} (hf : ∀ z, |f z| ≤ M) : |action ε S f| ≤ 2*M/S^2 := by
  letI := triangles_prob he ht
  rw [action,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=2*M/S^2) ?_).trans_eq (by rw [measureReal_univ_eq_one,mul_one])
  refine Filter.Eventually.of_forall fun u => ?_
  let t := template u
  have h : 2*M/S^2 = ∫ r in Ioi S, (r^3)⁻¹ * (4*M) := by rw [integral_mul_const,inv_cube_total hs]; ring
  rw [h]
  apply norm_integral_le_of_norm_le ((inv_cube_int hs).integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hs.trans hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < (r^3)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left (pair_bound t r hf) (by positivity)

theorem H_bound {ε S : ℝ} (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) {E F : Set Plane} (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ∞) :
    |H ε S E F| ≤ 2 * volume.real E / S^2 := action_bound he ht hs (overlap_bound hE hF hm)

theorem H_diag (ε : ℝ) {S : ℝ} (hs : 0 < S) {E : Set Plane} (hE : MeasurableSet E)
    (hm : volume E ≠ ∞) : 0 ≤ H ε S E E := by
  apply integral_nonneg
  intro u
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hs.trans hr
  exact mul_nonneg (by positivity) (pair_positive hE hm (template u) r)

#print axioms inv_cube_int
#print axioms inv_cube_total
#print axioms action_mass
#print axioms action_bound
#print axioms H_bound
#print axioms H_diag
end Paper1Tail.Planar
end
