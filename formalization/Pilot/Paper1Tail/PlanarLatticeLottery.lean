import Pilot.Paper1Tail.PlanarLatticeBottom
import Pilot.Paper1Tail.PlanarChampion

/-! Connect the site ancestry to the shared draw at each parent. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1600000
variable (B : ℝ) (r : Priorities)

def liftStep (j : ℕ) := up B r (j+1)

def voteMass (j : ℕ) (y v : Site) := mass B r j (y+v)

variable {B r} (hr : regular B r)
include hr

theorem branch_eq (q : Bottom B r) (j : ℕ) :
    Planar.branch (liftStep B r) j q.val = ancestor B r (j+1) q.val := by
  induction j with
  | zero => exact (bottom_self hr q).symm
  | succ j ih =>
    change up B r (j+1) (Planar.branch (liftStep B r) j q.val) = _
    rw [ih]
    rfl

theorem branch_mesh (q : Bottom B r) (j : ℕ) :
    mesh point B r (j+1) (Planar.branch (liftStep B r) j q.val) := by
  rw [branch_eq hr]
  exact ancestor_mem hr _ _

variable (hB : 100 ≤ B)
include hB

omit hr in
theorem vote_total (j : ℕ) (y : Site) :
    ∑ v ∈ children B r j y, voteMass B r j y v = mass B r (j+1) y :=
  children_total r hB j y

theorem pos_vote {j : ℕ} {y : Site} (hy : mesh point B r (j+2) y) :
    0 < ∑ v ∈ children B r j y, voteMass B r j y v := by
  rw [vote_total hB]
  have hb : 0 < B := by linarith
  exact lt_of_lt_of_le (by positivity) (size_bounds r hB hr hy).1

omit hB in
theorem child_mesh {j : ℕ} {y v : Site} (hv : v ∈ children B r j y) :
    mesh point B r (j+1) (y+v) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  rw [branch,add_sub_cancel]
  exact ancestor_mem hr _ _

theorem mass_pos {j : ℕ} {y : Site} (hy : mesh point B r (j+1) y) : 0 < mass B r j y := by
  have hb : 0 < B := by linarith
  exact lt_of_lt_of_le (by positivity) (size_bounds r hB hr hy).1

theorem another_child {j : ℕ} {y v : Site} (hy : mesh point B r (j+2) y)
    (hv : v ∈ children B r j y) : ∃ u ∈ children B r j y, u ≠ v := by
  by_contra! hn
  have he : children B r j y = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv,hn⟩
  have ht := children_total r hB j y
  rw [he,sum_singleton] at ht
  have hb : 0 < B := by linarith
  have ha := (size_bounds r hB hr (child_mesh hr hv)).2
  have hl := (size_bounds r hB hr hy).1
  rw [show B*100^(j+1) = 100*(B*100^j) by rw [pow_succ]; ring] at hl
  have hdt : 2*mass B r j (y+v) ≤ mass B r (j+1) y := (child_fraction (by positivity) ha hl).2
  linarith [mass_pos hr hB hy]

#print axioms mass_pos
#print axioms another_child
#print axioms branch_eq
#print axioms branch_mesh
#print axioms vote_total
#print axioms pos_vote
#print axioms child_mesh
end Paper1Tail.Planar.Lattice
end
