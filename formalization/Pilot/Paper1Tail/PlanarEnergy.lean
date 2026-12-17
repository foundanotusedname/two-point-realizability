import Pilot.Paper1Tail.PlanarOverlap

/-! Translation identifies the cell test of the signed displacement
kernel with a product of two signed cell sums, at each fixed scale. -/
open Paper1Tail.Kernel MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
variable {E F : Set Plane}

theorem pair_translate (he : MeasurableSet E) (hf : MeasurableSet F) (hm : volume E ≠ ∞)
    (a b : Plane) : Integrable (fun x => cell E (x+a) * cell F (x+b)) ∧
    (∫ x, cell E (x+a)*cell F (x+b)) = overlap E F (b-a) := by
  let f (x : Plane) := cell E x * cell F (x+(b-a))
  have hi := cell_product_int he hf hm (b-a)
  have h : (fun x => cell E (x+a)*cell F (x+b)) = f ∘ (· + a) := by
    ext x
    simp only [Function.comp_apply,f,show x+a+(b-a) = x+b by abel]
  rw [h]
  exact ⟨((measurePreserving_add_right volume a).integrable_comp hi.aestronglyMeasurable).mpr hi,
    integral_add_right_eq_self f a⟩

def signedCell (t : Template) (r : ℝ) (E : Set Plane) (x : Plane) :=
  ∑ i, t.q i * cell E (x + r • t.u i)

def pairSum (t : Template) (r : ℝ) (f : Plane → ℝ) :=
  ∑ i, ∑ j, t.q i * t.q j * f (r • (t.u j - t.u i))

theorem pair_integral (he : MeasurableSet E) (hf : MeasurableSet F) (hm : volume E ≠ ∞)
    (t : Template) (r : ℝ) :
    Integrable (fun x => signedCell t r E x * signedCell t r F x) ∧
    (∫ x, signedCell t r E x * signedCell t r F x) = pairSum t r (overlap E F) := by
  let g (i j : Idx) (x : Plane) := (t.q i * t.q j) * (cell E (x+r • t.u i) * cell F (x+r • t.u j))
  have hi (i j) : Integrable (g i j) := (pair_translate he hf hm _ _).1.const_mul _
  have h (x : Plane) : signedCell t r E x * signedCell t r F x = ∑ i, ∑ j, g i j x := by
    unfold signedCell
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold g; ring
  simp only [h]
  have hh (i) := integrable_finset_sum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finset_sum _ (fun i _ => hh i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hh i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [integral_const_mul,(pair_translate he hf hm _ _).2,smul_sub]

theorem pair_positive (he : MeasurableSet E) (hm : volume E ≠ ∞) (t : Template) (r : ℝ) :
    0 ≤ pairSum t r (overlap E E) := by
  rw [← (pair_integral he he hm t r).2]
  exact integral_nonneg fun x => mul_self_nonneg _

theorem pair_bound (t : Template) (r : ℝ) {M : ℝ} {f : Plane → ℝ} (hf : ∀ z, |f z| ≤ M) :
    |pairSum t r f| ≤ 4*M := by
  calc
    _ ≤ ∑ i, ∑ j, |t.q i| * |t.q j| * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (by positivity)
    _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum,t.absolute_mass]; ring

#print axioms pair_translate
#print axioms pair_integral
#print axioms pair_positive
#print axioms pair_bound
end Paper1Tail.Planar
end
