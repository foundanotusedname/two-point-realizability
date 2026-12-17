import Mathlib.Data.Real.Pi.Bounds
import Pilot.Paper1Tail.PlanarFillRegion
import Pilot.Paper1Tail.PlanarLatticeSites

/-! The generic row hypotheses for the actual bottom cells. The unit
neighbors lie in the same cell whenever the origin was selected. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Paper1Tail.Planar.Lattice
open scoped Real
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1900000
local instance geometryCells : MeasurableSpace (Finset Site) := ⊤
variable {B : ℝ} {r : Priorities}

def bottomOwner (B : ℝ) (r : Priorities) := ancestor B r 1
def bottomSites (B : ℝ) (r : Priorities) := sites B r 0

theorem bottom_owner_meas (B : ℝ) (x : Site) : Measurable (fun r => bottomOwner B r x) :=
  ancestor_meas B 1 x

theorem bottom_sites_meas (B : ℝ) (a : Site) : Measurable (fun r => bottomSites B r a) :=
  apply_finite (F:=fun r => sites B r 0 a) (sites_event B 0 a) id

theorem bottom_owner_shift (B : ℝ) (r : Priorities) (b x : Site) :
    bottomOwner B r (b+x) = b + bottomOwner B (translated b r) x := ancestor_shift B r b 1 x

variable (hB : 100 ≤ B)
include hB

theorem bottom_sites_shift (r : Priorities) (b a : Site) :
    bottomSites B r (b+a) = Paper1.Closure.Tiling.tr b (bottomSites B (translated b r) a) :=
  sites_shift r hB b 0 a

theorem bottom_partition (r : Priorities) (x a : Site) :
    x ∈ bottomSites B r a ↔ bottomOwner B r x = a := sites_mem r hB

variable (hr : regular B r)
include hr

theorem bottom_diameter (a : Site) (u : Plane) (hu : u ∈ region (bottomSites B r a))
    (v : Plane) (hv : v ∈ region (bottomSites B r a)) : dist u v ≤ 4*B := by
  unfold bottomSites at hu hv
  rw [← territory_region r hB] at hu hv
  have h₁ := mem_ball.mp (territory_outer hr hB 0 a hu)
  have h₂ := mem_ball.mp (territory_outer hr hB 0 a hv)
  rw [pow_zero,mul_one] at h₁ h₂
  linarith [dist_triangle_right u v (point a)]

theorem bottom_size (a : Site) (ha : (bottomSites B r a).Nonempty) :
    π/16*B^2 ≤ ((bottomSites B r a).card:ℝ) := by
  obtain ⟨x,hx⟩ := ha
  have hm : Planar.mesh point B r 1 a := (bottom_partition hB r x a).mp hx ▸ ancestor_mem hr 1 x
  simpa only [pow_zero,mul_one] using (size_bounds r hB hr (j:=0) hm).1

theorem bottom_two (x : Site) : 2 ≤ (bottomSites B r (bottomOwner B r x)).card := by
  have ha := bottom_size hB hr (bottomOwner B r x) ⟨x,(bottom_partition hB r x _).mpr rfl⟩
  have hh : (2:ℝ) ≤ π/16*B^2 := by
    have ht : (100:ℝ)^2 ≤ B^2 := pow_le_pow_left₀ (by norm_num) hB _
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg B)]
  exact_mod_cast hh.trans ha

theorem bottom_near_zero (h₀ : Planar.mesh point B r 1 0) (y : Site) (hy : ‖point y‖ ≤ 1) :
    bottomOwner B r y = 0 := by
  apply (bottom_partition hB r y 0).mp
  apply (point_region _ _).mp
  rw [bottomSites,← territory_region r hB]
  apply territory_inner hr hB h₀
  rw [mem_ball,point_zero,dist_zero_right,pow_zero,mul_one]
  linarith

theorem bottom_unit (h₀ : Planar.mesh point B r 1 0) (y : Site) (hy : ‖point y‖ = 1) :
    bottomOwner B r 0 = bottomOwner B r y := by
  rw [bottom_near_zero hB hr h₀ y hy.le,bottom_near_zero hB hr h₀ 0 (by simp [point_zero])]

#print axioms bottom_owner_meas
#print axioms bottom_sites_meas
#print axioms bottom_owner_shift
#print axioms bottom_sites_shift
#print axioms bottom_partition
#print axioms bottom_diameter
#print axioms bottom_size
#print axioms bottom_two
#print axioms bottom_near_zero
#print axioms bottom_unit
end Paper1Tail.PlanarFill
end
