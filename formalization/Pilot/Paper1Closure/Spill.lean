import Pilot.Paper1Closure.PartialSize
import Pilot.Paper1Closure.TileBoundary
import Pilot.Paper1Closure.Remainder
import Pilot.Paper1Closure.CellScale

/-! Reserve enough full tiles to make the remainder feasible. The bounds
hold for every choice of the specified number of complete tiles. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open Paper1.Closure.Flow Paper1.Closure.Voronoi
noncomputable section
namespace Paper1.Closure.Tiling
variable {d n a r : ℕ} {w : Tape d} {A D : Finset (Grid d)} {c : Grid d} {α η : ℝ}

def spill (n : ℕ) (c : Grid d) (A D : Finset (Grid d)) := rest n c A ∪ D.biUnion (tile n)

theorem spill_disjoint (hD : D ⊆ full n c A) : Disjoint (rest n c A) (D.biUnion (tile n)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨b,hb,hx'⟩ := mem_biUnion.mp hy
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨b,hD hb,hx'⟩)

theorem spill_count (hD : D ⊆ full n c A) :
    (spill n c A D).card = (rest n c A).card + D.card*n^d := by
  rw [spill,card_union_of_disjoint (spill_disjoint hD),tiled_card (hD.trans (full_hit _ _ _))]

theorem spill_boundary (hd : 2 ≤ d) (hn : 0 < n) (hD : D ⊆ full n c A) :
    (boundarySize (axis d 0) (axis d 1) (spill n c A D):ℝ)/2 ≤
      2*(rest n c A).card + 2*((spill n c A D).card:ℝ)/n := by
  let u := axis d 0
  let v := axis d 1
  have he := (boundary_add u v (spill_disjoint hD)).trans
    (add_le_add (boundary_trivial u v _) (tiled_boundary hd hn (hD.trans (full_hit _ _ _))))
  have hs : (0:ℝ) ≤ (rest n c A).card/(n:ℝ) := by positivity
  rw [spill_count hD]
  unfold spill
  push_cast
  unfold u v at he
  simp only [div_eq_mul_inv] at he hs ⊢
  linarith

theorem spill_feasible (hd : 2 ≤ d) (ha : 0 < α) (hn : 8/α ≤ (n:ℝ))
    (hD : D ⊆ full n c A) (hsize : D.card = reserve α (n^d) (rest n c A).card) :
    (boundarySize (axis d 0) (axis d 1) (spill n c A D):ℝ) ≤ α*(spill n c A D).card := by
  have hn' : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 8/α) hn)
  have he := spill_boundary hd hn' hD
  rw [spill_count hD,hsize] at he ⊢
  rw [Nat.cast_add,Nat.cast_mul] at he
  exact reserve_capacity ha (pow_pos hn' d) hn he

theorem scale_reserve (hn : 0 < n) (hα : 0 < α) (hη : 0 < η)
    (hw : ∀ q, (available r w q).Nonempty) (hc : centers (ball d r) w c)
    (ha : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2)
    (hb : (1+8/α)*(2*d*((n^d:ℕ):ℝ)*(2*(r:ℝ)+1)^(d-1)) + ((n^d:ℕ):ℝ) ≤
      min η (1/2)*(2*(a:ℝ)+1)^d) :
    let G := region r w c
    let k := reserve α (n^d) (rest n c G).card
    k ≤ (full n c G).card ∧ ∀ D ⊆ full n c G, D.card = k →
      ((spill n c G D).card:ℝ) ≤ η*G.card := by
  intro G k
  have hs : ((rest n c G).card:ℝ) ≤ 2*d*((n^d:ℕ):ℝ)*(2*(r:ℝ)+1)^(d-1) := by
    exact_mod_cast rest_bound hn hw c
  have hg : (2*(a:ℝ)+1)^d ≤ (G.card:ℝ) := by exact_mod_cast region_lower hw hc ha
  have hm : min η (1/2) * (G.card:ℝ) =
      min η (1/2) * ((rest n c G).card + (full n c G).card * ((n^d:ℕ):ℝ)) := by
    congr 1
    exact_mod_cast (rest_count n c G).symm
  have hh := (add_le_add (mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+8/α by positivity))
    (le_refl ((n^d:ℕ):ℝ))).trans hb
  have he := hh.trans (mul_le_mul_of_nonneg_left hg (le_min hη.le (by norm_num)))
  rw [hm] at he
  obtain ⟨hl,hu⟩ := reserve_fits hα (pow_pos hn d) he
  refine ⟨hl,fun D hD hsize => ?_⟩
  rw [spill_count hD,hsize]
  rw [← show ((rest n c G).card:ℝ) + (full n c G).card*((n^d:ℕ):ℝ) = G.card by
    exact_mod_cast rest_count n c G]
  exact hu

#print axioms spill
#print axioms spill_disjoint
#print axioms spill_count
#print axioms spill_boundary
#print axioms spill_feasible
#print axioms scale_reserve
end Paper1.Closure.Tiling
end
