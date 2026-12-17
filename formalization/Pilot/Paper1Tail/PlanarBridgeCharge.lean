import Pilot.Paper1Tail.PlanarRecipient
import Pilot.Paper1Tail.PlanarMeasurable

/-! The physical cell charge and the bounded test used under the integral.
Clipping is inactive at every configuration of nonzero candidate weight. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε R : ℝ}
set_option maxHeartbeats 1600000

def cellCharge (E : Set Plane) (x : Plane) (y : Triangle) :=
  cell E x - ∑ i, bary (fun j => y j - x) i * cell E (y i)

def test (E F : Set Plane) (x : Plane) (y : Triangle) :=
  max (-4) (min 4 (cellCharge E x y * cellCharge F x y))

def weighted (ε R : ℝ) (E F : Set Plane) (z : Plane × Triangle) :=
  candidate ε R z.1 z.2 * (cellCharge E z.1 z.2 * cellCharge F z.1 z.2)

theorem cellCharge_meas (he : MeasurableSet E) : Measurable (Function.uncurry (cellCharge E)) := by
  have h : Measurable (fun z : Plane × Triangle => fun j => z.2 j - z.1) :=
    measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst
  refine ((cell_meas he).comp measurable_fst).sub (Finset.measurable_sum _ fun i _ => ?_)
  exact ((bary_meas i).comp h).mul ((cell_meas he).comp ((measurable_pi_apply i).comp measurable_snd))

theorem test_meas (he : MeasurableSet E) (hf : MeasurableSet F) : Measurable (Function.uncurry (test E F)) :=
  measurable_const.max (measurable_const.min ((cellCharge_meas he).mul (cellCharge_meas hf)))

theorem weighted_meas (ε R : ℝ) (he : MeasurableSet E) (hf : MeasurableSet F) :
    Measurable (weighted ε R E F) :=
  (candidate_meas ε R).mul ((cellCharge_meas he).mul (cellCharge_meas hf))

theorem test_bound (E F : Set Plane) (x : Plane) (y : Triangle) : |test E F x y| ≤ 4 := by
  rw [test,abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem signed_bound (t : Template) (r : ℝ) (E : Set Plane) (x : Plane) :
    |signedCell t r E x| ≤ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← t.absolute_mass]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (cell_bounds _ _).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (cell_bounds _ _).2

theorem charge_points (E : Set Plane) (x : Plane) {r : ℝ} (hr : 0 < r) {u : Triangle} (hu : Good u) :
    cellCharge E x (points x r u) = signedCell (template u) r E x := by
  classical
  rw [cellCharge,signedCell]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [template,dif_pos hu,templateOf,Fin.cons_zero,Fin.cons_succ,smul_zero,add_zero,one_mul,
    neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg,points,add_sub_cancel_left,bary_dilate u hr.ne']

theorem test_points (E F : Set Plane) (x : Plane) {r : ℝ} (hr : 0 < r) {u : Triangle} (hu : Good u) :
    test E F x (points x r u) = signedCell (template u) r E x * signedCell (template u) r F x := by
  have hb : |signedCell (template u) r E x * signedCell (template u) r F x| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (signed_bound _ _ _ _) (signed_bound _ _ _ _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  rw [test,charge_points E x hr hu,charge_points F x hr hu,min_eq_right (abs_le.mp hb).2,
    max_eq_right (abs_le.mp hb).1]

theorem candidate_witness (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hr : 0 < R) {x : Plane} {y : Triangle} (hc : candidate ε R x y ≠ 0) :
    ∃ (r : ℝ) (u : Triangle), 0 < r ∧ Good u ∧ y = points x r u := by
  by_contra hn
  apply hc
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r h
  have hp := hr.trans_le h.1
  have hq : normalized x r y ∉ tube ε :=
    fun hu => hn ⟨r,_,hp,tube_good he ht hu,(points_normalized x hp y).symm⟩
  rw [cost,density,indicator_of_not_mem hq,mul_zero]

theorem weighted_eq (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hr : 0 < R) (E F : Set Plane) (x : Plane) (y : Triangle) :
    weighted ε R E F (x,y) = candidate ε R x y * test E F x y := by
  by_cases hc : candidate ε R x y = 0
  · simp [weighted,hc]
  obtain ⟨r,u,hp,hu,rfl⟩ := candidate_witness he ht hr hc
  simp only [weighted,test_points E F x hp hu,charge_points E x hp hu,charge_points F x hp hu]

#print axioms cellCharge
#print axioms test
#print axioms weighted
#print axioms cellCharge_meas
#print axioms test_meas
#print axioms weighted_meas
#print axioms test_bound
#print axioms signed_bound
#print axioms charge_points
#print axioms test_points
#print axioms candidate_witness
#print axioms weighted_eq
end Paper1Tail.Planar.Bridge
end
