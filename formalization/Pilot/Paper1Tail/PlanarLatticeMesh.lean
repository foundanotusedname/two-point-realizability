import Pilot.Paper1Tail.PlanarLatticeMeas
import Pilot.Paper1Tail.PlanarLatticeDistance
import Pilot.Paper1Tail.PlanarCenters

/-! Covariant measurable ancestry of lattice sites in the actual mesh. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1800000
abbrev Priorities := ℕ → Site → ℝ
variable (B : ℝ) (r : Priorities)

def up (j : ℕ) := parent (mesh point B r (j+1)) (B*100^j)

def ancestor : ℕ → Site → Site
  | 0, x => x
  | j+1, x => up B r j (ancestor j x)

def translated (b : Site) (r : Priorities) : Priorities := fun j x => r j (b+x)

theorem mesh_shift (b : Site) (j : ℕ) (x : Site) :
    mesh point B (translated b r) j x ↔ mesh point B r j (b+x) :=
  mesh_equiv point B (translated b r) (Equiv.addLeft b) (fun a c => (translate_dist b a c).symm)
    r (fun _ _ => rfl) j x

theorem up_shift (b : Site) (j : ℕ) (x : Site) :
    up B r j (b+x) = b + up B (translated b r) j x := by
  have h : (fun a => mesh point B r (j+1) (b+a)) = mesh point B (translated b r) (j+1) :=
    funext fun a => propext (mesh_shift B r b _ a).symm
  rw [up,parent_shift,h,up]

theorem ancestor_shift (b : Site) (j : ℕ) (x : Site) :
    ancestor B r j (b+x) = b + ancestor B (translated b r) j x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ancestor,ih,up_shift,ancestor]

theorem up_meas (j : ℕ) (x : Site) : Measurable (fun w => up B w j x) :=
  parent_meas (mesh_meas point B (j+1)) _ _

theorem ancestor_meas (j : ℕ) (x : Site) : Measurable (fun w => ancestor B w j x) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih => exact read_site ih (f:=fun w => up B w j) (up_meas B j)

def regular := ∀ j,
  (∀ x y, mesh point B r (j+1) x → mesh point B r (j+1) y → x ≠ y →
    B*100^j < dist (point x) (point y)) ∧
  (∀ x, mesh point B r j x → ∃ y, mesh point B r (j+1) y ∧ dist (point x) (point y) ≤ B*100^j)

variable {B r} (hr : regular B r)
include hr

theorem up_spec {j : ℕ} {x : Site} (hx : mesh point B r j x) :
    mesh point B r (j+1) (up B r j x) ∧ dist (point x) (point (up B r j x)) ≤ B*100^j ∧
    ∀ y, mesh point B r (j+1) y → dist (point x) (point (up B r j x)) ≤ dist (point x) (point y) :=
  parent_spec ((hr j).2 x hx)

theorem ancestor_mem (j : ℕ) (x : Site) : mesh point B r j (ancestor B r j x) := by
  induction j with
  | zero => exact True.intro
  | succ j ih => exact (up_spec hr ih).1

theorem ancestor_step (j : ℕ) (x : Site) :
    dist (point (ancestor B r j x)) (point (ancestor B r (j+1) x)) ≤ B*100^j :=
  (up_spec hr (ancestor_mem hr j x)).2.1

theorem ancestor_nearest (j : ℕ) (x y : Site) (hy : mesh point B r (j+1) y) :
    dist (point (ancestor B r j x)) (point (ancestor B r (j+1) x)) ≤
      dist (point (ancestor B r j x)) (point y) :=
  (up_spec hr (ancestor_mem hr j x)).2.2 y hy

#print axioms mesh_shift
#print axioms up_shift
#print axioms ancestor_shift
#print axioms up_meas
#print axioms ancestor_meas
#print axioms up_spec
#print axioms ancestor_mem
#print axioms ancestor_step
#print axioms ancestor_nearest
end Paper1Tail.Planar.Lattice
end
