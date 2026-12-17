import Pilot.Paper1Closure.BoxTiling
import Pilot.Paper1Closure.FullBoundary

/-! Boundary estimates when complete tiles are moved into the remainder. -/
open Finset Paper1Full.Resampling Paper1.Boxes.OldGroups Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n : ℕ} {A B : Finset (Grid d)} {c : Grid d}

theorem overlap_translation (A : Finset (Grid d)) (b u : Grid d) :
    overlap (A.image (fun x => b+x)) u = overlap A u := by
  unfold overlap
  rw [sum_image (fun _ _ _ _ he => add_left_cancel he)]
  apply sum_congr rfl
  intro x _
  simp only [add_assoc,mem_image,add_right_inj,exists_eq_right]

theorem tile_boundary (hd : 2 ≤ d) (hn : 0 < n) (b : Grid d) :
    (boundarySize (axis d 0) (axis d 1) (tile n b):ℝ) = 4 * (n:ℝ)^d / n := by
  rw [← cube_boundary hd hn,boundary_overlap,boundary_overlap,tile_card,box_sites_card,
    tile,overlap_translation,overlap_translation]

theorem overlap_mono (u : Grid d) (h : A ⊆ B) :
    overlap A u ≤ ∑ x ∈ A, if x+u ∈ B then (1:ℝ) else 0 := by
  apply sum_le_sum
  intro x _
  by_cases ha : x+u ∈ A
  · rw [if_pos ha,if_pos (h ha)]
  · rw [if_neg ha]
    split <;> norm_num

theorem boundary_add (u v : Grid d) (h : Disjoint A B) :
    (boundarySize u v (A ∪ B):ℝ) ≤ boundarySize u v A + (boundarySize u v B:ℝ) := by
  have ho (t : Grid d) : overlap A t + overlap B t ≤ overlap (A ∪ B) t := by
    unfold overlap
    rw [sum_union h]
    exact add_le_add (overlap_mono t subset_union_left) (overlap_mono t subset_union_right)
  rw [boundary_overlap,boundary_overlap,boundary_overlap,card_union_of_disjoint h,Nat.cast_add]
  linarith [ho u,ho v]

theorem boundary_trivial (u v : Grid d) (A : Finset (Grid d)) :
    (boundarySize u v A:ℝ) ≤ 4*(A.card:ℝ) := by
  have h (t : Grid d) : 0 ≤ overlap A t := by
    apply sum_nonneg
    intro x _
    split <;> norm_num
  rw [boundary_overlap]
  linarith [h u,h v]

theorem tiled_boundary (hd : 2 ≤ d) (hn : 0 < n) {D : Finset (Grid d)}
    (hD : D ⊆ hits n c A) :
    (boundarySize (axis d 0) (axis d 1) (D.biUnion (tile n)):ℝ) ≤
      D.card * (4*(n:ℝ)^d/n) := by
  induction D using Finset.induction_on with
  | empty => simp [boundary_overlap,overlap]
  | @insert b D hb ih =>
    have hD' : D ⊆ hits n c A := (subset_insert _ _).trans hD
    have hdis : Disjoint (tile n b) (D.biUnion (tile n)) := by
      apply disjoint_left.mpr
      intro z hz h
      obtain ⟨a,ha,hz'⟩ := mem_biUnion.mp h
      have he := (corner_of_hit (hD (mem_insert_self b D)) hz).symm.trans (corner_of_hit (hD' ha) hz')
      exact hb (he.symm ▸ ha)
    rw [biUnion_insert,card_insert_of_not_mem hb,Nat.cast_add,Nat.cast_one]
    apply (boundary_add _ _ hdis).trans
    rw [tile_boundary hd hn]
    linarith [ih hD']

#print axioms overlap_translation
#print axioms tile_boundary
#print axioms overlap_mono
#print axioms boundary_add
#print axioms boundary_trivial
#print axioms tiled_boundary
end Paper1.Closure.Tiling
end
