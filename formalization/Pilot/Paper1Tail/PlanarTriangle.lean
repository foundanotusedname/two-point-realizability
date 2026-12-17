import Pilot.Paper1Tail.BarycentricKernel

/-! Real barycentric coordinates of the origin, for an ordered triangle
of arbitrary nonzero signed area. -/
open Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
abbrev Triangle := Fin 3 → Plane

def cross (x y : Plane) := x 0 * y 1 - x 1 * y 0

def area (u : Triangle) := cross (u 1) (u 2) + cross (u 2) (u 0) + cross (u 0) (u 1)

def bary (u : Triangle) (i : Fin 3) :=
  ![cross (u 1) (u 2), cross (u 2) (u 0), cross (u 0) (u 1)] i / area u

theorem bary_sum (u : Triangle) (hu : area u ≠ 0) : ∑ i, bary u i = 1 := by
  simp only [bary,← Finset.sum_div]
  rw [div_eq_iff hu,one_mul]
  simp [Fin.sum_univ_succ,area,add_assoc]

theorem bary_dipole (u : Triangle) : ∑ i, bary u i • u i = 0 := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_succ,bary,cross,div_eq_mul_inv] <;> ring

theorem bary_dilate (u : Triangle) {r : ℝ} (hr : r ≠ 0) (i : Fin 3) :
    bary (fun j => r • u j) i = bary u i := by
  have h (x y : Plane) : cross (r • x) (r • y) = r^2 * cross x y := by simp [cross]; ring
  have ha : area (fun j => r • u j) = r^2 * area u := by simp only [area,h]; ring
  fin_cases i <;> simp only [bary,ha,h] <;> simp [mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

def Good (u : Triangle) : Prop := area u ≠ 0 ∧
  (∀ i, 1/5 < bary u i ∧ bary u i < 1/2) ∧
  (∀ i, 9/10 < ‖u i‖ ∧ ‖u i‖ < 11/10) ∧
  ∀ i j, i ≠ j → 3/2 < ‖u j - u i‖ ∧ ‖u j - u i‖ < 2

def templateOf (u : Triangle) (hu : Good u) : Template where
  u := Fin.cons (0:Plane) u
  q := Fin.cons (1:ℝ) (fun i => -bary u i)
  origin := rfl
  center := rfl
  beta := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using And.intro (hu.2.1 i).1.le (hu.2.1 i).2.le
  mass := by rw [Fin.sum_univ_succ]; simp [Finset.sum_neg_distrib,bary_sum u hu.1]
  dipole := by rw [Fin.sum_univ_succ]; simp [Finset.sum_neg_distrib,bary_dipole]
  short := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using And.intro (hu.2.2.1 i).1.le (hu.2.2.1 i).2.le
  long := by
    intro i j
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        intro _ _ hij
        have ht := hu.2.2.2 i j fun h => hij (congrArg Fin.succ h)
        simpa using And.intro ht.1.le ht.2.le

#print axioms bary_sum
#print axioms bary_dipole
#print axioms bary_dilate
#print axioms templateOf
end Paper1Tail.Planar
end
