import Pilot.Paper1Tail.PlanarBridgePick

/-! The algorithm has a finite envelope for every fixed table, even if
some weights vanish or the supplied uniforms lie outside the unit interval. -/
open MeasureTheory Finset
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {I J : Type} (k : ℕ) (d : J) (Λ : ℝ) (L : I → ℕ) (P : I → Finset I)
  (β : I → J → I → ℝ) (b : I → ℝ) (T : I → Finset J) (W : I → J → ℝ)
set_option maxHeartbeats 1600000

theorem picked_range (w : J → ℝ) (u : ℝ) (l : List J) :
    drawList d w l u = d ∨ drawList d w l u ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [drawList]
    split
    · exact ih.imp id (List.mem_cons_of_mem _)
    · exact Or.inr List.mem_cons_self

theorem picked_bound (ω : I → ℝ) (j i : I) :
    |β j (Paper1Tail.Planar.select d T W ω j) i| ≤ |β j d i| + ∑ p ∈ T j, |β j p i| := by
  have h : Paper1Tail.Planar.select d T W ω j = d ∨ Paper1Tail.Planar.select d T W ω j ∈ (T j).toList :=
    picked_range d (fun p => W j p / ∑ q ∈ T j, W j q) (ω j) (T j).toList
  rcases h with h | h
  · rw [h]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  · exact le_add_of_nonneg_of_le (abs_nonneg _)
      (single_le_sum (f:=fun p => |β j p i|) (fun _ _ => abs_nonneg _) (mem_toList.mp h))

def envelope (A : Finset I) := ∑ i ∈ A, (|b i| +
  (∑ j ∈ P i, (|β j d i| + ∑ p ∈ T j, |β j p i|) * ((k:ℝ)+1)) + ((k:ℝ)+1))

theorem raw_bound (A : Finset I) (ω u : I → ℝ) :
    |raw k d Λ L P β b T W A ω u| ≤ envelope k d P β b T A := by
  let α := fun j => β j (Paper1Tail.Planar.select d T W ω j)
  let V := variance Λ T W
  have hn := fun i => noise_bound k L P α b V i u
  unfold raw count envelope
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ (hn i))
  unfold load
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have h := picked_bound d β T W ω j i
  exact mul_le_mul h (hn j) (abs_nonneg _) ((abs_nonneg _).trans h)

#print axioms picked_range
#print axioms picked_bound
#print axioms envelope
#print axioms raw_bound
end Paper1Tail.Planar.Bridge
end
