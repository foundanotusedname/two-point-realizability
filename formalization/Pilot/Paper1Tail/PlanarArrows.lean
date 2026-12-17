import Pilot.Paper1Tail.PlanarAveragedCounts

/-! The three arrows chosen by each source, and their exact contributions
to a cell. Different arrow targets may belong to the same bottom cell. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar
variable {I J : Type} [DecidableEq I] (R : I → J → Fin 3 → I) (α : I → J → Fin 3 → ℝ)

def arrows (i : I) (p : J) (j : I) := ∑ c, if R i p c = j then α i p c else 0

theorem arrows_bound {i : I} {p : J} (ha : ∀ c, 0 ≤ α i p c) (hs : ∑ c, α i p c = 1) (j : I) :
    |arrows R α i p j| ≤ 1 := by
  have h : 0 ≤ arrows R α i p j := by
    refine sum_nonneg fun c _ => ?_
    split <;> simp [ha c]
  rw [abs_of_nonneg h,← hs]
  refine sum_le_sum fun c _ => ?_
  split <;> simp [ha c]

theorem arrow_charge (P : I → Finset I) (A : Finset I) {i : I} {p : J}
    (hp : ∀ c, i ∈ P (R i p c)) :
    charge P (arrows R α) A i p = (if i ∈ A then (1:ℝ) else 0) -
      ∑ c, if R i p c ∈ A then α i p c else 0 := by
  unfold charge
  congr 1
  have he (j : I) : (if i ∈ P j then arrows R α i p j else 0) = arrows R α i p j := by
    split
    · rfl
    next h =>
      symm
      refine sum_eq_zero fun c _ => if_neg ?_
      exact fun e => h (e ▸ hp c)
  simp_rw [he,arrows]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by rw [sum_ite_eq]

theorem arrows_into (P : I → Finset I) (A : Finset I) {i : I} {p : J}
    (hp : ∀ c, i ∈ P (R i p c)) {X : Type*} (x : I → X) (E : Set X) [DecidablePred (· ∈ E)]
    (hE : ∀ j, x j ∈ E ↔ j ∈ A) :
    charge P (arrows R α) A i p = (if x i ∈ E then (1:ℝ) else 0) -
      ∑ c, if x (R i p c) ∈ E then α i p c else 0 := by
  rw [arrow_charge R α P A hp]
  simp only [hE]

#print axioms arrows_bound
#print axioms arrow_charge
#print axioms arrows_into
end Paper1Tail.Planar
end
