import Pilot.Paper1Closure.BoundaryCard
import Pilot.Paper1Boxes.PlanePartition

/-! No nonempty feasible piece can have a single site. -/
open Paper1.Boxes.OldGroups Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {φ : ℝ} {A : Finset (Grid d)}

theorem axis_ne (i : Fin d) : axis d i.val ≠ 0 := by
  intro h
  have hh := congrFun h i
  simp [axis] at hh

theorem singleton_boundary (hd : 2 ≤ d) (x : Grid d) :
    (boundarySize (axis d 0) (axis d 1) {x}:ℝ) = 4 := by
  have h0 : axis d 0 ≠ 0 := axis_ne (⟨0,by omega⟩ : Fin d)
  have h1 : axis d 1 ≠ 0 := axis_ne (⟨1,by omega⟩ : Fin d)
  rw [boundary_overlap]
  simp only [overlap,sum_singleton,mem_singleton,add_eq_left,h0,h1,if_false,card_singleton]
  norm_num

theorem feasible_card (hd : 2 ≤ d) (ha : A.Nonempty)
    (hb : (boundarySize (axis d 0) (axis d 1) A:ℝ) ≤ min φ (1-φ) * A.card) :
    2 ≤ A.card := by
  have hpos := card_pos.mpr ha
  by_contra hh
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  rw [singleton_boundary hd,card_singleton,Nat.cast_one,mul_one] at hb
  linarith [min_le_left φ (1-φ),min_le_right φ (1-φ)]

#print axioms axis_ne
#print axioms singleton_boundary
#print axioms feasible_card
end Paper1.Closure.Flow
end
