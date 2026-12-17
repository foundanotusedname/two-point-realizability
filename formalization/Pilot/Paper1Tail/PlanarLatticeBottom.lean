import Pilot.Paper1Tail.PlanarLatticeVotes

/-! The countable index of bottom cells is the set of selected centers.
On every regular mesh it partitions the whole plane without empty cells. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Set
open scoped Real Classical Function
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1900000
variable (B : ℝ) (r : Priorities)

abbrev Bottom := {x : Site // mesh point B r 1 x}

def cell (q : Bottom B r) := territory B r 0 q.val

theorem cells_disjoint : Pairwise (Disjoint on cell B r) := by
  intro c d h
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h (Subtype.ext (((territory_mem B r).mp hx).symm.trans ((territory_mem B r).mp hy)))

variable {B r} (hr : regular B r)
include hr

theorem center_self {j : ℕ} {x : Site} (hx : mesh point B r (j+1) x) :
    up B r j x = x := by
  have h := (up_spec hr (mesh_nested point B r hx)).2.2 x hx
  rw [dist_self] at h
  exact point_injective (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

theorem bottom_self (q : Bottom B r) : ancestor B r 1 q.val = q.val := center_self hr q.property

theorem cells_cover : ⋃ q, cell B r q = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨⟨_,ancestor_mem hr 1 (index x)⟩,(territory_mem B r).mpr rfl⟩

omit hr in
theorem cell_meas (hB : 100 ≤ B) (q : Bottom B r) : MeasurableSet (cell B r q) := by
  rw [cell,territory_region r hB]
  exact region_meas _

variable (hB : 100 ≤ B)
include hB

theorem initial_area (q : Bottom B r) : area B r q.val 0 = volume.real (cell B r q) := by
  rw [area,bottom_self hr,cell,territory_card r hB,mass]

theorem cell_pos (q : Bottom B r) : 0 < volume.real (cell B r q) := by
  rw [← initial_area hr hB]
  exact area_pos hB hr _ _

theorem cell_size (q : Bottom B r) : π/16*B^2 ≤ volume.real (cell B r q) ∧
    volume.real (cell B r q) ≤ 4*π*B^2 := by
  rw [← initial_area hr hB]
  simpa only [pow_zero,mul_one] using area_bounds hB hr q.val 0

omit hB in
theorem bottom_nonempty : Nonempty (Bottom B r) :=
  ⟨⟨_,ancestor_mem hr 1 0⟩⟩

#print axioms cells_disjoint
#print axioms center_self
#print axioms bottom_self
#print axioms cells_cover
#print axioms cell_meas
#print axioms initial_area
#print axioms cell_pos
#print axioms cell_size
#print axioms bottom_nonempty
end Paper1Tail.Planar.Lattice
end
