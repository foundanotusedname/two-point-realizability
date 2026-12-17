import Pilot.Paper1Closure.BoxCrossing

/-! The disjoint full tiles and the uncovered sites, with an explicit
upper bound on the number of uncovered sites in a Voronoi cell. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n r : ℕ} {w : Tape d} {A : Finset (Grid d)} {c x b : Grid d}

def full (n : ℕ) (c : Grid d) (A : Finset (Grid d)) :=
  (hits n c A).filter fun b => tile n b ⊆ A

def rest (n : ℕ) (c : Grid d) (A : Finset (Grid d)) := A \ (full n c A).biUnion (tile n)

theorem full_hit (n : ℕ) (c : Grid d) (A : Finset (Grid d)) : full n c A ⊆ hits n c A :=
  filter_subset _ _

theorem full_sub (n : ℕ) (c : Grid d) (A : Finset (Grid d)) :
    (full n c A).biUnion (tile n) ⊆ A := by
  intro x hx
  obtain ⟨b,hb,hy⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hb).2 hy

theorem rest_count (n : ℕ) (c : Grid d) (A : Finset (Grid d)) :
    (rest n c A).card + (full n c A).card*n^d = A.card := by
  rw [← tiled_card (full_hit n c A),rest,card_sdiff_add_card_eq_card (full_sub n c A)]

theorem allEnds_bound (hw : ∀ q, (available r w q).Nonempty) (c : Grid d) :
    (allEnds (region r w c)).card ≤ 2*d*(2*r+1)^(d-1) := by
  let A := region r w c
  calc
    _ ≤ ∑ i : Fin d, (upperEnds i A ∪ lowerEnds i A).card := card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2*(2*r+1)^(d-1) := by
      apply sum_le_sum
      intro i _
      apply (card_union_le _ _).trans
      rw [lower_card,two_mul]
      exact add_le_add (endpoint_bound hw i c) (endpoint_bound hw i c)
    _ = _ := by simp [mul_left_comm,mul_assoc,mul_comm]

theorem rest_bound (hn : 0 < n) (hw : ∀ q, (available r w q).Nonempty) (c : Grid d) :
    (rest n c (region r w c)).card ≤ 2*d*n^d*(2*r+1)^(d-1) := by
  let A := region r w c
  have hsub : rest n c A ⊆ ((allEnds A).image (corner n c)).biUnion (tile n) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    have hhit : corner n c x ∈ hits n c A := mem_image_of_mem _ ha
    have hbad : ¬ tile n (corner n c x) ⊆ A := fun he =>
      hb (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hhit,he⟩,in_own hn c x⟩)
    exact mem_biUnion.mpr ⟨_,partial_crossing hn hhit hbad,in_own hn c x⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ b ∈ (allEnds A).image (corner n c), (tile n b).card := card_biUnion_le
    _ = ((allEnds A).image (corner n c)).card * n^d := by simp [tile_card]
    _ ≤ (2*d*(2*r+1)^(d-1))*n^d := Nat.mul_le_mul_right _ (card_image_le.trans (allEnds_bound hw c))
    _ = _ := by ring

#print axioms full
#print axioms rest
#print axioms full_hit
#print axioms full_sub
#print axioms rest_count
#print axioms allEnds_bound
#print axioms rest_bound
end Paper1.Closure.Tiling
end
