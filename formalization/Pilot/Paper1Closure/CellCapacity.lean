import Pilot.Paper1Closure.CellLines
import Pilot.Paper1Closure.BoundaryCard

/-! The two-direction capacity estimate for actual nearest-center cells. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.OldGroups
open Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Voronoi
variable {d r : ℕ} {w : Tape d} {c : Grid d}

theorem endpoint_overlap (i : Fin d) (A : Finset (Grid d)) :
    ((upperEnds i A).card:ℝ) + overlap A (axis d i.val) = A.card := by
  unfold upperEnds overlap
  rw [← sum_boole]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ A, (1:ℝ) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x + axis d i.val ∈ A <;> simp [h]
    _ = _ := by simp

theorem cell_boundary (hd : 2 ≤ d) (hw : ∀ q, (available r w q).Nonempty) (c : Grid d) :
    (boundarySize (axis d 0) (axis d 1) (region r w c):ℝ) ≤ 4*(2*(r:ℝ)+1)^(d-1) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have he (k : Fin d) : ((upperEnds k (region r w c)).card:ℝ) ≤ (2*(r:ℝ)+1)^(d-1) := by
    exact_mod_cast endpoint_bound hw k c
  rw [boundary_overlap]
  have hi := endpoint_overlap i (region r w c)
  have hj := endpoint_overlap j (region r w c)
  change _ + overlap _ (axis d 0) = _ at hi
  change _ + overlap _ (axis d 1) = _ at hj
  linarith [he i,he j]

theorem cell_capacity (hd : 2 ≤ d) (hw : ∀ q, (available r w q).Nonempty)
    (hc : centers (ball d r) w c) {a : ℕ} (ha : 4*(d:ℤ)*(a:ℤ)^2 ≤ (r:ℤ)^2)
    {α : ℝ} (hα : 0 ≤ α) (hb : 4*(2*(r:ℝ)+1)^(d-1) ≤ α*(2*(a:ℝ)+1)^d) :
    (boundarySize (axis d 0) (axis d 1) (region r w c):ℝ) ≤ α*(region r w c).card := by
  apply (cell_boundary hd hw c).trans
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hα
  exact_mod_cast region_lower hw hc ha

#print axioms endpoint_overlap
#print axioms cell_boundary
#print axioms cell_capacity
end Paper1.Closure.Voronoi
end
