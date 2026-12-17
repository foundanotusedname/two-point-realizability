import Pilot.Paper1Tail.PlanarPacking

/-! Geometry of repeated nearest-parent projection from the unit squares.
The small disk is owned by its center regardless of how ties are broken. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped Real Function
noncomputable section
namespace Paper1Tail.Planar
variable (base : Plane → Plane) (parent : ℕ → Plane → Plane)

def address : ℕ → Plane → Plane
  | 0 => base
  | j+1 => fun x => parent j (address j x)

def tile (j : ℕ) (y : Plane) := {x | address base parent (j+1) x = y}

theorem tile_disjoint (j : ℕ) : Pairwise (Disjoint on tile base parent j) := by
  intro x y h
  exact Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)

theorem tile_nested (j : ℕ) (y : Plane) :
    tile base parent j y ⊆ tile base parent (j+1) (parent (j+1) y) := by
  intro x hx
  exact congrArg (parent (j+1)) hx

theorem address_meas (hb : Measurable base) (hp : ∀ j, Measurable (parent j)) (n : ℕ) :
    Measurable (address base parent n) := by
  induction n with
  | zero => exact hb
  | succ j ih => exact (hp j).comp ih

theorem tile_meas (hb : Measurable base) (hp : ∀ j, Measurable (parent j)) (j : ℕ) (y : Plane) :
    MeasurableSet (tile base parent j y) := address_meas base parent hb hp (j+1) (measurableSet_singleton y)

variable {B : ℝ} (hB : 100 ≤ B) (hb : ∀ x, dist x (base x) < 1)
    (hp : ∀ j x, dist (address base parent j x) (address base parent (j+1) x) ≤ B*100^j)
include hB hb hp

theorem prev_close (j : ℕ) (x : Plane) : dist x (address base parent j x) < B*100^j/4 := by
  induction j with
  | zero => simp only [address,pow_zero,mul_one]; linarith [hb x]
  | succ j ih =>
    have h := dist_triangle x (address base parent j x) (address base parent (j+1) x)
    have hB' : 0 < B := by linarith
    rw [pow_succ]
    linarith [hp j x,show 0 < B*100^j by positivity]

theorem tile_outer (j : ℕ) (y : Plane) : tile base parent j y ⊆ ball y (2*(B*100^j)) := by
  intro x hx
  change address base parent (j+1) x = y at hx
  rw [mem_ball,← hx]
  have hB' : 0 < B := by linarith
  linarith [prev_close base parent hB hb hp j x,hp j x,
    dist_triangle x (address base parent j x) (address base parent (j+1) x),show 0 < B*100^j by positivity]

theorem tile_diameter (j : ℕ) (y : Plane) :
    ∀ x ∈ tile base parent j y, ∀ z ∈ tile base parent j y, dist x z < 4*(B*100^j) := by
  intro x hx z hz
  have he := tile_outer base parent hB hb hp j y
  linarith [mem_ball.mp (he hx),mem_ball.mp (he hz),dist_triangle x y z,dist_comm z y]

variable (V : ℕ → Set Plane)
    (hm : ∀ j x, address base parent (j+1) x ∈ V j)
    (hn : ∀ j x, ∀ y ∈ V j, dist (address base parent j x) (address base parent (j+1) x) ≤
      dist (address base parent j x) y)
    (hsep : ∀ j, ∀ y ∈ V j, ∀ z ∈ V j, y ≠ z → B*100^j < dist y z)
include hm hn hsep

theorem tile_inner (j : ℕ) {y : Plane} (hy : y ∈ V j) :
    ball y (B*100^j/4) ⊆ tile base parent j y := by
  intro x hx
  rw [mem_ball] at hx
  change address base parent (j+1) x = y
  by_contra he
  let a := address base parent j x
  let b := address base parent (j+1) x
  have h₁ : dist x a < B*100^j/4 := prev_close base parent hB hb hp j x
  have h₂ : dist a b ≤ dist a y := hn j x y hy
  have h₃ : B*100^j < dist b y := hsep j b (hm j x) y hy he
  linarith [dist_triangle a x y,dist_triangle b a y,dist_comm a x,dist_comm b a]

theorem tile_area (j : ℕ) {y : Plane} (hy : y ∈ V j) :
    π/16*(B*100^j)^2 ≤ volume.real (tile base parent j y) ∧
    volume.real (tile base parent j y) ≤ 4*π*(B*100^j)^2 := by
  have hB' : 0 < B := by linarith
  exact cell_area y (by positivity) (tile_inner base parent hB hb hp V hm hn hsep j hy)
    (tile_outer base parent hB hb hp j y)

#print axioms tile_disjoint
#print axioms tile_nested
#print axioms address_meas
#print axioms tile_meas
#print axioms prev_close
#print axioms tile_outer
#print axioms tile_diameter
#print axioms tile_inner
#print axioms tile_area
end Paper1Tail.Planar
end
