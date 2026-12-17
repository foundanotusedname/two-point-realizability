import Pilot.Paper1Closure.BoundaryCard

/-! The lattice tiling relative to a center. Lower corners are computed
using Euclidean residues, including for negative coordinates. -/
open Finset Paper1Full.Resampling Paper1.Boxes Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n : ℕ} {x y b c : Grid d}

def tile (n : ℕ) (b : Grid d) := (boxSites d n).image (fun z => b+z)

theorem tile_card (n : ℕ) (b : Grid d) : (tile n b).card = n^d := by
  rw [tile,card_image_of_injective _ (fun _ _ he => add_left_cancel he),box_sites_card]

theorem in_tile : x ∈ tile n b ↔ ∀ i, b i ≤ x i ∧ x i < b i + n := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    intro i
    simp only [Pi.add_apply,embed]
    have hi := (t i).isLt
    omega
  · intro hx
    let t : Site d n := fun i => ⟨(x i - b i).toNat,by have := hx i;omega⟩
    refine mem_image.mpr ⟨embed t,mem_image_of_mem embed (mem_univ t),?_⟩
    funext i
    simp only [Pi.add_apply,embed,t]
    have := hx i
    omega

def corner (n : ℕ) (c x : Grid d) : Grid d := fun i => x i - (x i - c i) % (n:ℤ)

theorem corner_shift (n : ℕ) (u c x : Grid d) : corner n (u+c) (u+x) = u+corner n c x := by
  funext i
  simp only [corner,Pi.add_apply]
  rw [show u i+x i - (u i+c i) = x i-c i by abel]
  abel

theorem in_own (hn : 0 < n) (c x : Grid d) : x ∈ tile n (corner n c x) := by
  apply in_tile.mpr
  intro i
  have h0 := Int.emod_nonneg (x i - c i) (by omega : (n:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (x i - c i) (by omega : 0 < (n:ℤ))
  unfold corner
  omega

theorem corner_const (hy : y ∈ tile n (corner n c x)) : corner n c y = corner n c x := by
  funext i
  let t := corner n c x i
  have ht : (t - c i) % (n:ℤ) = 0 := by
    have he : t - c i = (x i - c i) - (x i - c i) % (n:ℤ) := by unfold t corner;ring
    rw [he,Int.sub_emod,Int.emod_emod,sub_self,Int.zero_emod]
  have hi : t ≤ y i ∧ y i < t + n := in_tile.mp hy i
  have he : (y i - c i) % (n:ℤ) = y i - t := by
    rw [show y i - c i = (y i - t) + (t - c i) by ring,Int.add_emod,ht,add_zero,Int.emod_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  change y i - (y i - c i) % (n:ℤ) = t
  omega

def hits (n : ℕ) (c : Grid d) (A : Finset (Grid d)) := A.image (corner n c)

theorem corner_of_hit {A : Finset (Grid d)} (hb : b ∈ hits n c A)
    (hx : x ∈ tile n b) : corner n c x = b := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hb
  exact corner_const hx

theorem tile_disjoint {A : Finset (Grid d)} {D : Finset (Grid d)} (hD : D ⊆ hits n c A) :
    Set.PairwiseDisjoint (↑D : Set (Grid d)) (tile n) := by
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro z hz hz'
  exact hab ((corner_of_hit (hD ha) hz).symm.trans (corner_of_hit (hD hb) hz'))

theorem tiled_card {A : Finset (Grid d)} {D : Finset (Grid d)} (hD : D ⊆ hits n c A) :
    (D.biUnion (tile n)).card = D.card * n^d := by
  rw [card_biUnion (tile_disjoint hD)]
  simp [tile_card]

#print axioms tile
#print axioms tile_card
#print axioms in_tile
#print axioms corner
#print axioms corner_shift
#print axioms in_own
#print axioms corner_const
#print axioms hits
#print axioms corner_of_hit
#print axioms tile_disjoint
#print axioms tiled_card
end Paper1.Closure.Tiling
end
