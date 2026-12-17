import Pilot.Paper1Closure.PositionRows

/-! The displacement lookup is exactly one entry when the translated
site stays in the box, and vanishes otherwise. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n : ℕ} {x y c : Grid d}

theorem coord_difference (i j : Site d n) : diff i j = coords () j - coords () i := rfl

theorem position_hit (hn : 0 < n) (D : Site d n → Site d n → ℝ) (hy : y ∈ tile n (corner n c x)) :
    byPosition (y-x) D () (relative hn c x) = D (relative hn c x) (relative hn c y) := by
  let i := relative hn c x
  let j := relative hn c y
  have hx : corner n c x + coords () i = x := relative_corner hn c x
  have hy' : corner n c x + coords () j = y := by
    have h := relative_corner hn c y
    rw [corner_const hy] at h
    exact h
  have he : diff i j = y-x := by
    rw [coord_difference]
    calc
      _ = (corner n c x + coords () j) - (corner n c x + coords () i) := by abel
      _ = _ := by rw [hy',hx]
  change (∑ k, if diff i k = y-x then D i k else 0) = D i j
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · exact if_pos he
  · intro k _ hk
    apply if_neg
    intro h
    have eq := h.trans he.symm
    rw [coord_difference,coord_difference] at eq
    exact hk (coords_inj (sub_left_inj.mp eq))

theorem position_miss (hn : 0 < n) (D : Site d n → Site d n → ℝ) (hy : y ∉ tile n (corner n c x)) :
    byPosition (y-x) D () (relative hn c x) = 0 := by
  refine sum_eq_zero fun j _ => if_neg ?_
  intro h
  rw [coord_difference] at h
  have hx := relative_corner hn c x
  have he : y = corner n c x + coords () j := by
    calc
      y = x+(y-x) := by abel
      _ = (corner n c x + coords () (relative hn c x)) + (coords () j - coords () (relative hn c x)) := by rw [hx,h]
      _ = _ := by abel
  exact hy (he.symm ▸ tile_coords (corner n c x) j)

#print axioms coord_difference
#print axioms position_hit
#print axioms position_miss
end Paper1.Closure.Tiling
end
