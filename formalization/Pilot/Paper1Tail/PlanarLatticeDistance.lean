import Pilot.Paper1Tail.PlanarLattice

/-! The unit-separated embedding used in the priority mesh. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Lattice

theorem coordinate_le (x : Site) (i : Fin 2) : |(x i:ℝ)| ≤ dist (point x) 0 := by
  rw [dist_zero_right,← point_apply,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (point x) i

theorem separated (x y : Site) (h : x ≠ y) : 1 ≤ dist (point x) (point y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have h₁ : (1:ℤ) ≤ |(x-y) i| := by
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hi)
    simpa only [Pi.sub_apply] using (show 1 ≤ |x i-y i| by omega)
  have h₂ : (1:ℝ) ≤ |((x-y) i : ℝ)| := by exact_mod_cast h₁
  have hh := h₂.trans (coordinate_le (x-y) i)
  rwa [dist_zero_right,point_sub,← dist_eq_norm] at hh

theorem translate_dist (b x y : Site) : dist (point (b+x)) (point (b+y)) = dist (point x) (point y) := by
  rw [point_add,point_add,dist_add_left]

theorem point_box {x : Site} {n : ℕ} (h : dist (point x) 0 ≤ (n:ℝ)) : x ∈ box 2 n := by
  apply (box_mem _).mpr
  intro i
  have ha := abs_le.mp ((coordinate_le x i).trans h)
  exact_mod_cast ha

#print axioms coordinate_le
#print axioms separated
#print axioms translate_dist
#print axioms point_box
end Paper1Tail.Planar.Lattice
end
