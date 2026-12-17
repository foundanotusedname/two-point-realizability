import Pilot.Paper1Tail.PlanarCount

/-! Collect the errors of the slots of one cell. The coefficient of a
source is one for its own cell, less all weights it sends into the cell. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} [DecidableEq I] (P : I → Finset I) (β : I → I → ℝ)

def touch (A : Finset I) := A ∪ A.biUnion P

def coeff (A : Finset I) (j : I) :=
  (if j ∈ A then (1:ℝ) else 0) - ∑ i ∈ A, if j ∈ P i then β j i else 0

theorem coeff_off {A : Finset I} {j : I} (hj : j ∉ touch P A) : coeff P β A j = 0 := by
  have h₀ : j ∉ A := fun h => hj (mem_union.mpr (Or.inl h))
  have h₁ (i) (hi : i ∈ A) : j ∉ P i := fun h => hj (mem_union.mpr
    (Or.inr (mem_biUnion.mpr ⟨i,hi,h⟩)))
  rw [coeff,if_neg h₀,sum_eq_zero (fun i hi => if_neg (h₁ i hi)),sub_zero]

theorem collect_weights (A S : Finset I) (hs : touch P A ⊆ S) (x : I → ℝ) :
    (∑ j ∈ S, coeff P β A j * x j) =
    ∑ i ∈ A, (x i - ∑ j ∈ P i, β j i * x j) := by
  have ha : A ⊆ S := fun _ hj => hs (mem_union.mpr (Or.inl hj))
  have hp (i) (hi : i ∈ A) : P i ⊆ S := fun _ hj => hs (mem_union.mpr
    (Or.inr (mem_biUnion.mpr ⟨i,hi,hj⟩)))
  simp only [coeff,sub_mul,sum_sub_distrib,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  congr 1
  · rw [← sum_filter,show S.filter (· ∈ A) = A by ext j; rw [mem_filter]; exact and_iff_right_of_imp (fun h => ha h)]
  · rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter,show S.filter (· ∈ P i) = P i by ext j; rw [mem_filter]; exact and_iff_right_of_imp (fun h => hp i hi h)]

theorem count_collect (k : ℕ) (L : I → ℕ) (b V : I → ℝ) (A S : Finset I)
    (hs : touch P A ⊆ S) (ω : I → ℝ) :
    count k L P β b V A ω - ∑ i ∈ A, b i = ∑ j ∈ S, coeff P β A j * noise k L P β b V j ω := by
  rw [collect_weights P β A S hs (fun j => noise k L P β b V j ω),count,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold load; ring

#print axioms coeff_off
#print axioms collect_weights
#print axioms count_collect
end Paper1Tail.Planar
end
