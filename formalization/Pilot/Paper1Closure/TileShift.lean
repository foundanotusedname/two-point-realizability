import Pilot.Paper1Closure.Refinement

/-! Translation covariance of every step of the partition, including the
lexicographic selection in partially covered cells. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d : ℕ}

def tr (u : Grid d) (A : Finset (Grid d)) := A.image (fun x => u+x)

theorem mem_tr (u x : Grid d) (A : Finset (Grid d)) : u+x ∈ tr u A ↔ x ∈ A := by
  simp [tr]

theorem card_tr (u : Grid d) (A : Finset (Grid d)) : (tr u A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem tr_sub (u : Grid d) (A B : Finset (Grid d)) : tr u A ⊆ tr u B ↔ A ⊆ B := by
  constructor
  · intro h x hx
    exact (mem_tr u x B).mp (h ((mem_tr u x A).mpr hx))
  · exact fun h => image_mono (fun z => u+z) h

theorem tr_sdiff (u : Grid d) (A B : Finset (Grid d)) : tr u A \ tr u B = tr u (A \ B) := by
  ext y
  obtain ⟨x,rfl⟩ : ∃ x, y = u+x := ⟨y-u,by abel⟩
  rw [mem_sdiff,mem_tr,mem_tr,mem_tr,mem_sdiff]

theorem tile_tr (u b : Grid d) (n : ℕ) : tile n (u+b) = tr u (tile n b) := by
  simp only [tile,tr,image_image,Function.comp_def,add_assoc]

theorem hits_tr (u c : Grid d) (n : ℕ) (A : Finset (Grid d)) :
    hits n (u+c) (tr u A) = tr u (hits n c A) := by
  simp only [hits,tr,image_image,Function.comp_def,corner_shift]

theorem full_tr (u c : Grid d) (n : ℕ) (A : Finset (Grid d)) :
    full n (u+c) (tr u A) = tr u (full n c A) := by
  ext y
  obtain ⟨x,rfl⟩ : ∃ x, y = u+x := ⟨y-u,by abel⟩
  rw [mem_tr,full,full,mem_filter,mem_filter,hits_tr,mem_tr,tile_tr,tr_sub]

theorem packed_tr (u : Grid d) (n : ℕ) (D : Finset (Grid d)) :
    (tr u D).biUnion (tile n) = tr u (D.biUnion (tile n)) := by
  ext y
  obtain ⟨x,rfl⟩ : ∃ x, y = u+x := ⟨y-u,by abel⟩
  rw [mem_tr,mem_biUnion,mem_biUnion]
  constructor
  · rintro ⟨b,hb,ht⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    rw [tile_tr,mem_tr] at ht
    exact ⟨z,hz,ht⟩
  · rintro ⟨b,hb,ht⟩
    exact ⟨u+b,(mem_tr _ _ _).mpr hb,by rw [tile_tr,mem_tr];exact ht⟩

theorem rest_tr (u c : Grid d) (n : ℕ) (A : Finset (Grid d)) :
    rest n (u+c) (tr u A) = tr u (rest n c A) := by
  rw [rest,full_tr,packed_tr,tr_sdiff,rest]

theorem moved_tr (α : ℝ) (u c : Grid d) (n : ℕ) (A : Finset (Grid d)) :
    moved α n (u+c) (tr u A) = tr u (moved α n c A) := by
  rw [moved,full_tr,rest_tr,card_tr]
  exact lex_shift u c _ _

theorem leftover_tr (α : ℝ) (u c : Grid d) (n : ℕ) (A : Finset (Grid d)) :
    leftover α n (u+c) (tr u A) = tr u (leftover α n c A) := by
  rw [leftover,spill,rest_tr,moved_tr,packed_tr,leftover,spill]
  exact (image_union _ _).symm

theorem patch_tr (α : ℝ) (u c x : Grid d) (n : ℕ) (A : Finset (Grid d)) :
    patch α n (u+c) (tr u A) (u+x) = tr u (patch α n c A x) := by
  simp only [patch,corner_shift,kept,full_tr,moved_tr,tr_sdiff,mem_tr,tile_tr,leftover_tr]
  split <;> rfl

theorem region_tr (r : ℕ) (w : Tape d) (u c : Grid d) :
    region r w (u+c) = tr u (region r (fun z => w (u+z)) c) := by
  have he : (box d r).image (fun z => u+c+z) = tr u ((box d r).image (fun z => c+z)) := by
    simp only [tr,image_image,Function.comp_def,add_assoc]
  ext y
  obtain ⟨x,rfl⟩ : ∃ x, y = u+x := ⟨y-u,by abel⟩
  rw [mem_tr,region,region,mem_filter,mem_filter,he,mem_tr,← cell_shift]
  simp

theorem piece_tr (α : ℝ) (n r : ℕ) (w : Tape d) (u x : Grid d) :
    piece α n r w (u+x) = tr u (piece α n r (fun z => w (u+z)) x) := by
  simp only [piece,← cell_shift r w u x,region_tr,patch_tr]

#print axioms tr
#print axioms mem_tr
#print axioms card_tr
#print axioms tr_sub
#print axioms tr_sdiff
#print axioms tile_tr
#print axioms hits_tr
#print axioms full_tr
#print axioms packed_tr
#print axioms rest_tr
#print axioms moved_tr
#print axioms leftover_tr
#print axioms patch_tr
#print axioms region_tr
#print axioms piece_tr
end Paper1.Closure.Tiling
end
