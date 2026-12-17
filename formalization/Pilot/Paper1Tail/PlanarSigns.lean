import Pilot.Paper1Tail.PlanarAverage
import Pilot.Paper1Tail.PlanarRadial

/-! Sign and exact support of the averaged cell form for arbitrary
measurable cells of finite area. -/
open MeasureTheory Set Metric Paper1Tail.Kernel
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
variable {ε S M : ℝ} {f : Plane → ℝ}

theorem cutoff_negative_radius (t : Template) (hs : 0 < S) {r : ℝ} (hr : r < 0) :
    t.phi S r = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  exact if_neg (not_le.mpr (hr.trans_le (mul_nonneg hs.le (norm_nonneg _))))

theorem action_radial (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (h0 : f 0 = 0) :
    action ε S f = ∫ u, (∫ r, (template u).phi S r * ((r^3)⁻¹ * circular f r)) ∂triangles ε := by
  rw [action_circular he ht hs hf hb]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => radial_formula hs (circular_meas hf)
    (circular_bound hb) ((circular_zero _).trans h0) (template u)

theorem action_nonpos (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (h0 : f 0 = 0)
    (hp : ∀ z, 0 ≤ f z) : action ε S f ≤ 0 := by
  rw [action_radial he ht hs hf hb h0]
  refine integral_nonpos fun u => integral_nonpos fun r => ?_
  rcases lt_or_ge r 0 with hr | hr
  · rw [cutoff_negative_radius (template u) hs hr,zero_mul]
    exact le_rfl
  · exact mul_nonpos_of_nonpos_of_nonneg ((template u).phi_nonpos hs r)
      (mul_nonneg (by positivity) (integral_nonneg fun _ => hp _))

theorem action_vanish (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M)
    (h0 : ∀ z, ‖z‖ ≤ 2*S → f z = 0) : action ε S f = 0 := by
  rw [action_radial he ht hs hf hb (h0 0 (by rw [norm_zero]; positivity))]
  have heq (u : Triangle) (r : ℝ) : (template u).phi S r * ((r^3)⁻¹ * circular f r) = 0 := by
    rcases lt_or_ge r 0 with hr | hr
    · rw [cutoff_negative_radius (template u) hs hr,zero_mul]
    rcases le_total (2*S) r with h | h
    · rw [Template.phi_eq_zero _ hs h,zero_mul]
    have hz (a : Circle) : f (toPlane ((a:ℂ)*r)) = 0 := by
      apply h0
      rw [toPlane.norm_map,norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hr]
      exact h
    simp only [circular,hz,integral_zero,mul_zero]
  simp only [heq,integral_zero]

theorem H_disjoint (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) {E F : Set Plane} (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ∞)
    (hd : Disjoint E F) : H ε S E F ≤ 0 :=
  action_nonpos he ht hs (overlap_meas hE hF) (overlap_bound hE hF hm)
    (overlap_disjoint hd) (overlap_nonneg E F)

theorem H_far (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) {E F : Set Plane} (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ∞)
    (hd : ∀ x ∈ E, ∀ y ∈ F, 2*S < dist x y) : H ε S E F = 0 :=
  action_vanish he ht hs (overlap_meas hE hF) (overlap_bound hE hF hm) (fun _ => overlap_far hd)

#print axioms cutoff_negative_radius
#print axioms action_radial
#print axioms action_nonpos
#print axioms action_vanish
#print axioms H_disjoint
#print axioms H_far
end Paper1Tail.Planar
end
