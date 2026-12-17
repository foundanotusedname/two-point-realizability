import Pilot.Paper1Tail.BarycentricKernel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Cell overlap as a measurable test function of the displacement. -/
open Paper1Tail.Kernel Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
variable {E F : Set Plane}

def cell (E : Set Plane) : Plane → ℝ := E.indicator (fun _ => 1)

def overlap (E F : Set Plane) (z : Plane) := ∫ x, cell E x * cell F (x + z)

theorem cell_meas (he : MeasurableSet E) : Measurable (cell E) := measurable_const.indicator he

theorem cell_bounds (E : Set Plane) (x : Plane) : 0 ≤ cell E x ∧ cell E x ≤ 1 := by
  by_cases h : x ∈ E <;> simp [cell,h]

theorem cell_product_int (he : MeasurableSet E) (hf : MeasurableSet F) (hm : volume E ≠ ∞)
    (z : Plane) : Integrable (fun x => cell E x * cell F (x+z)) := by
  have hi : Integrable (cell E) := (integrable_indicator_iff he).mpr (integrableOn_const.mpr (Or.inr hm.lt_top))
  refine hi.mono' ((cell_meas he).mul ((cell_meas hf).comp (measurable_id.add measurable_const))).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (cell_bounds E x).1 (cell_bounds F (x+z)).1)]
  exact mul_le_of_le_one_right (cell_bounds E x).1 (cell_bounds F (x+z)).2

theorem overlap_meas (he : MeasurableSet E) (hf : MeasurableSet F) : Measurable (overlap E F) := by
  have h : Measurable (fun p : Plane × Plane => cell E p.2 * cell F (p.2 + p.1)) :=
    ((cell_meas he).comp measurable_snd).mul ((cell_meas hf).comp (measurable_snd.add measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem overlap_nonneg (E F : Set Plane) (z : Plane) : 0 ≤ overlap E F z :=
  integral_nonneg fun x => mul_nonneg (cell_bounds E x).1 (cell_bounds F (x+z)).1

theorem overlap_bound (he : MeasurableSet E) (hf : MeasurableSet F) (hm : volume E ≠ ∞)
    (z : Plane) : |overlap E F z| ≤ volume.real E := by
  have hi : Integrable (cell E) := (integrable_indicator_iff he).mpr (integrableOn_const.mpr (Or.inr hm.lt_top))
  rw [abs_of_nonneg (overlap_nonneg E F z)]
  refine (integral_mono (cell_product_int he hf hm z) hi (fun x =>
    mul_le_of_le_one_right (cell_bounds E x).1 (cell_bounds F (x+z)).2)).trans_eq ?_
  rw [cell,integral_indicator_const _ he,smul_eq_mul,mul_one]

theorem overlap_off {z : Plane} (h : ∀ x ∈ E, x + z ∉ F) : overlap E F z = 0 := by
  unfold overlap
  have he : ∀ x, cell E x * cell F (x+z) = 0 := fun x => by
    by_cases hx : x ∈ E
    · simp [cell,h x hx]
    · simp [cell,hx]
  simp only [he,integral_zero]

theorem overlap_disjoint (h : Disjoint E F) : overlap E F 0 = 0 := by
  apply overlap_off
  intro x hx
  rw [add_zero]
  exact Set.disjoint_left.mp h hx

theorem overlap_far {r : ℝ} (h : ∀ x ∈ E, ∀ y ∈ F, r < dist x y) {z : Plane} (hz : ‖z‖ ≤ r) :
    overlap E F z = 0 := by
  apply overlap_off
  intro x hx hy
  have ht := h x hx (x+z) hy
  rw [dist_self_add_right] at ht
  exact (not_lt.mpr hz) ht

#print axioms cell_meas
#print axioms cell_bounds
#print axioms cell_product_int
#print axioms overlap_meas
#print axioms overlap_nonneg
#print axioms overlap_bound
#print axioms overlap_off
#print axioms overlap_disjoint
#print axioms overlap_far
end Paper1Tail.Planar
end
