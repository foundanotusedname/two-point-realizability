import Pilot.Paper1Closure.BoundaryCard

/-! The boundary ratio of the two-dimensional masked flow in a d-dimensional box. -/
open Paper1.Boxes Paper1Full.Resampling Finset Paper1.Boxes.OldGroups
noncomputable section
namespace Paper1.Closure.Flow
variable {d n : ℕ}

theorem unit_window (hn : 0 < n) (i : Fin d) :
    window n (axis d i.val) = 1 - 1/(n:ℝ) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  have hm : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr h1)
  unfold window
  rw [prod_eq_single i]
  · simp only [axis,ite_true,sideWeight,Int.cast_one,abs_one,max_eq_left hm]
  · intro j _ hj
    have hne : j.val ≠ i.val := fun e => hj (Fin.ext e)
    simp [axis,hne,sideWeight]
  · simp

theorem cube_boundary (hd : 2 ≤ d) (hn : 0 < n) :
    (boundarySize (axis d 0) (axis d 1) (boxSites d n):ℝ) = 4 * (n:ℝ)^d / n := by
  rw [boundary_overlap,box_sites_card,Nat.cast_pow,box_overlap hn,box_overlap hn,
    unit_window hn (⟨0,by omega⟩ : Fin d),unit_window hn (⟨1,by omega⟩ : Fin d)]
  ring

theorem cube_capacity (hd : 2 ≤ d) {φ : ℝ} (hφ : 0 < φ) (hφ' : φ < 1)
    (hn : 8 / min φ (1-φ) ≤ (n:ℝ)) :
    (boundarySize (axis d 0) (axis d 1) (boxSites d n):ℝ) ≤ min φ (1-φ)*(boxSites d n).card := by
  have ha : 0 < min φ (1-φ) := lt_min hφ (by linarith)
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hh := (div_le_iff₀ ha).mp hn
  rw [cube_boundary hd (by exact_mod_cast hn'),box_sites_card,Nat.cast_pow,div_le_iff₀ hn']
  calc
    _ ≤ ((n:ℝ)*min φ (1-φ)) * (n:ℝ)^d := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

#print axioms unit_window
#print axioms cube_boundary
#print axioms cube_capacity
end Paper1.Closure.Flow
end
