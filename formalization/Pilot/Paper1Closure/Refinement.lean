import Pilot.Paper1Closure.LexReserve

/-! The actual refinement is defined pointwise on the infinite lattice.
Every site belongs to its assigned piece. All its other members receive
exactly the same piece, including when the remainder is empty. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open Paper1.Closure.Flow Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n a r : ℕ} {w : Tape d} {A : Finset (Grid d)} {x y c : Grid d} {α η : ℝ}

def kept (α : ℝ) (n : ℕ) (c : Grid d) (A : Finset (Grid d)) := full n c A \ moved α n c A

def patch (α : ℝ) (n : ℕ) (c : Grid d) (A : Finset (Grid d)) (x : Grid d) :=
  if corner n c x ∈ kept α n c A then tile n (corner n c x) else leftover α n c A

theorem in_leftover (hn : 0 < n) (hx : x ∈ A) :
    x ∈ leftover α n c A ↔ corner n c x ∉ kept α n c A := by
  have east (D : Finset (Grid d)) (hD : D ⊆ full n c A) :
      x ∈ D.biUnion (tile n) ↔ corner n c x ∈ D := by
    constructor
    · intro he
      obtain ⟨b,hb,ht⟩ := mem_biUnion.mp he
      rw [corner_of_hit (full_hit _ _ _ (hD hb)) ht]
      exact hb
    · intro h
      exact mem_biUnion.mpr ⟨_,h,in_own hn c x⟩
  rw [leftover,spill,rest,mem_union,mem_sdiff,east _ (Subset.refl _),
    east (moved α n c A) (lex_sub _ _ _),kept,mem_sdiff]
  tauto

theorem leftover_sub (α : ℝ) (n : ℕ) (c : Grid d) (A : Finset (Grid d)) :
    leftover α n c A ⊆ A := by
  intro x hx
  rcases mem_union.mp hx with hr | hm
  · exact (mem_sdiff.mp hr).1
  · obtain ⟨b,hb,ht⟩ := mem_biUnion.mp hm
    have hf : b ∈ full n c A := lex_sub _ _ _ hb
    exact (mem_filter.mp hf).2 ht

theorem patch_sub (α : ℝ) (n : ℕ) (c : Grid d) (A : Finset (Grid d)) (x : Grid d) :
    patch α n c A x ⊆ A := by
  unfold patch
  split
  next h => exact (mem_filter.mp (mem_sdiff.mp h).1).2
  next => exact leftover_sub _ _ _ _

theorem patch_member (hn : 0 < n) (hx : x ∈ A) (α : ℝ) (c : Grid d) : x ∈ patch α n c A x := by
  unfold patch
  split
  next => exact in_own hn c x
  next h => exact (in_leftover hn hx).mpr h

theorem patch_const (hn : 0 < n) (hy : y ∈ patch α n c A x) :
    patch α n c A y = patch α n c A x := by
  have hm := patch_sub _ _ _ _ _ hy
  unfold patch at hy ⊢
  by_cases hx : corner n c x ∈ kept α n c A
  · rw [if_pos hx] at hy ⊢
    rw [corner_const hy,if_pos hx]
  · rw [if_neg hx] at hy ⊢
    rw [if_neg ((in_leftover hn hm).mp hy)]

def piece (α : ℝ) (n r : ℕ) (w : Tape d) (x : Grid d) :=
  let c := cellOwner r w x
  patch α n c (region r w c) x

theorem piece_member (hn : 0 < n) (hw : ∀ q, (available r w q).Nonempty) (α : ℝ) (x : Grid d) :
    x ∈ piece α n r w x := patch_member hn ((in_region hw).mpr rfl) α _

theorem piece_const (hn : 0 < n) (hw : ∀ q, (available r w q).Nonempty)
    (hy : y ∈ piece α n r w x) : piece α n r w y = piece α n r w x := by
  have hm : y ∈ region r w (cellOwner r w x) := patch_sub _ _ _ _ _ hy
  simp only [piece,(in_region hw).mp hm]
  exact patch_const hn hy

theorem piece_capacity (hd : 2 ≤ d) (hα : 0 < α) (hη : 0 < η) (hn : 8/α ≤ (n:ℝ))
    (hw : ∀ q, (available r w q).Nonempty)
    (ha : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2)
    (hb : (1+8/α)*(2*d*((n^d:ℕ):ℝ)*(2*(r:ℝ)+1)^(d-1)) + ((n^d:ℕ):ℝ) ≤
      min η (1/2)*(2*(a:ℝ)+1)^d) (x : Grid d) :
    let A := piece α n r w x
    (boundarySize (axis d 0) (axis d 1) A:ℝ) ≤ α*A.card := by
  have hn' := lt_of_lt_of_le (by positivity : (0:ℝ) < 8/α) hn
  have he := leftover_control hd hα hη hn hw (cell_member (hw x)).1 ha hb
  simp only [piece,patch]
  split
  · rw [tile_boundary hd (by exact_mod_cast hn'),tile_card,Nat.cast_pow,div_le_iff₀ hn']
    have h8 := (div_le_iff₀ hα).mp hn
    linarith [mul_le_mul_of_nonneg_right h8 (pow_nonneg hn'.le d),pow_nonneg hn'.le d]
  · exact he.2

#print axioms kept
#print axioms patch
#print axioms in_leftover
#print axioms leftover_sub
#print axioms patch_sub
#print axioms patch_member
#print axioms patch_const
#print axioms piece
#print axioms piece_member
#print axioms piece_const
#print axioms piece_capacity
end Paper1.Closure.Tiling
end
