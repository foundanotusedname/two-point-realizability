import Pilot.Paper1Tail.PlanarLatticeMesh
import Pilot.Paper1Tail.PlanarLatticeCells

/-! Ancestry determines the continuum tiles including boundary points.
The nearest-parent estimates give deterministic, scale-uniform bounds. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Set Metric
open scoped Real
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2100000
variable (B : ℝ) (r : Priorities)

def base : Plane → Plane := point ∘ index

def jump (j : ℕ) : Plane → Plane := point ∘ up B r j ∘ index

def centers (j : ℕ) := point '' {x | mesh point B r (j+1) x}

def territory (j : ℕ) (c : Site) := tile base (jump B r) j (point c)

theorem address_eq (n : ℕ) (x : Plane) : address base (jump B r) n x = point (ancestor B r n (index x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change point (up B r n (index (address base (jump B r) n x))) = _
    rw [ih,index_point,ancestor]

theorem territory_mem {j : ℕ} {x : Plane} {c : Site} :
    x ∈ territory B r j c ↔ ancestor B r (j+1) (index x) = c := by
  change address base (jump B r) (j+1) x = point c ↔ _
  rw [address_eq,point_injective.eq_iff]

variable {B r} (hr : regular B r)
include hr

theorem address_step (j : ℕ) (x : Plane) :
    dist (address base (jump B r) j x) (address base (jump B r) (j+1) x) ≤ B*100^j := by
  rw [address_eq,address_eq]
  exact ancestor_step hr j _

theorem address_mem (j : ℕ) (x : Plane) : address base (jump B r) (j+1) x ∈ centers B r j := by
  rw [address_eq]
  exact ⟨_,ancestor_mem hr _ _,rfl⟩

theorem address_nearest (j : ℕ) (x : Plane) (y : Plane) (hy : y ∈ centers B r j) :
    dist (address base (jump B r) j x) (address base (jump B r) (j+1) x) ≤
      dist (address base (jump B r) j x) y := by
  obtain ⟨a,ha,rfl⟩ := hy
  rw [address_eq,address_eq]
  exact ancestor_nearest hr _ _ _ ha

theorem centers_sep (j : ℕ) (y : Plane) (hy : y ∈ centers B r j) (z : Plane)
    (hz : z ∈ centers B r j) (hne : y ≠ z) : B*100^j < dist y z := by
  obtain ⟨a,ha,rfl⟩ := hy
  obtain ⟨b,hb,rfl⟩ := hz
  exact (hr j).1 a b ha hb (fun e => hne (congrArg point e))

variable (hB : 100 ≤ B)
include hB

theorem territory_outer (j : ℕ) (c : Site) :
    territory B r j c ⊆ ball (point c) (2*(B*100^j)) :=
  tile_outer base (jump B r) hB index_close (address_step hr) j (point c)

theorem territory_inner {j : ℕ} {c : Site} (hc : mesh point B r (j+1) c) :
    ball (point c) (B*100^j/4) ⊆ territory B r j c :=
  tile_inner base (jump B r) hB index_close (address_step hr) (centers B r) (address_mem hr)
    (address_nearest hr) (centers_sep hr) j ⟨c,hc,rfl⟩

theorem territory_area {j : ℕ} {c : Site} (hc : mesh point B r (j+1) c) :
    π/16*(B*100^j)^2 ≤ volume.real (territory B r j c) ∧
    volume.real (territory B r j c) ≤ 4*π*(B*100^j)^2 := by
  have h : 0 < B := by linarith
  exact cell_area _ (by positivity) (territory_inner hr hB hc) (territory_outer hr hB j c)

#print axioms address_eq
#print axioms territory_mem
#print axioms address_step
#print axioms address_mem
#print axioms address_nearest
#print axioms centers_sep
#print axioms territory_outer
#print axioms territory_inner
#print axioms territory_area
end Paper1Tail.Planar.Lattice
end
