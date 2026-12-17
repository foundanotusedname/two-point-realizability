import Pilot.Paper1Tail.PivotalPair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! A single update on a finite cell preserves the total value on every
branch and strictly decreases the number of fractional sites. -/
open Finset
noncomputable section
namespace Paper1Tail.Pivotal
variable {I : Type*} [Fintype I] [DecidableEq I]

def fractional (x : I → ℝ) : Finset I := univ.filter (fun i => 0 < x i ∧ x i < 1)

def direction (i j k : I) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)

def update (x : I → ℝ) (i j : I) (u : Bool) (k : I) :=
  x k + direction i j k * delta (x i) (x j) u

theorem update_sum (x : I → ℝ) (i j : I) (u : Bool) :
    ∑ k, update x i j u k = ∑ k, x k := by
  have hz : ∑ k, direction i j k = 0 := by simp [direction,sum_sub_distrib]
  simp only [update,sum_add_distrib,← Finset.sum_mul,hz,zero_mul,add_zero]

omit [Fintype I] in
theorem update_else (x : I → ℝ) {i j k : I} (h1 : k ≠ i) (h2 : k ≠ j) (u : Bool) :
    update x i j u k = x k := by simp [update,direction,h1,h2]

theorem update_progress {x : I → ℝ} (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    {i j : I} (hi : i ∈ fractional x) (hj : j ∈ fractional x) (hne : i ≠ j) (u : Bool) :
    (∀ k, 0 ≤ update x i j u k ∧ update x i j u k ≤ 1) ∧
    fractional (update x i j u) ⊂ fractional x := by
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  obtain ⟨ha,hb,hf,_⟩ := range_freeze h1.1 h1.2 h2.1 h2.2 u
  have ai : update x i j u i = x i + delta (x i) (x j) u := by simp [update,direction,hne]
  have aj : update x i j u j = x j - delta (x i) (x j) u := by
    simp [update,direction,hne.symm,sub_eq_add_neg]
  refine ⟨?_,?_,?_⟩
  · intro k
    by_cases hk : k = i
    · rw [hk,ai]; exact ha
    by_cases hl : k = j
    · rw [hl,aj]; exact hb
    rw [update_else _ hk hl]; exact hx k
  · intro k hk
    by_cases he : k = i
    · exact he.symm ▸ hi
    by_cases he' : k = j
    · exact he'.symm ▸ hj
    have hm := (mem_filter.mp hk).2
    rw [update_else _ he he'] at hm
    exact mem_filter.mpr ⟨mem_univ _,hm⟩
  · intro h
    have hfi := (mem_filter.mp (h hi)).2
    have hfj := (mem_filter.mp (h hj)).2
    rw [ai] at hfi
    rw [aj] at hfj
    rcases hf with (h|h)|(h|h) <;> linarith

omit [Fintype I] in
theorem direction_opposite (i j : I) {k l : I} (hkl : k ≠ l) :
    direction i j k * direction i j l ≤ 0 := by
  unfold direction
  split_ifs <;> first | (exfalso; apply hkl; subst_vars; rfl) | norm_num

theorem update_moments {x : I → ℝ} {i j : I} (hi : i ∈ fractional x) (hj : j ∈ fractional x)
    (k l : I) (hkl : k ≠ l) :
    average (x i) (x j) (fun u => update x i j u k) = x k ∧
    average (x i) (x j) (fun u => update x i j u k * update x i j u l) ≤ x k * x l := by
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  obtain ⟨ha,hb,_⟩ := branches h1.1 h1.2 h2.1 h2.2
  obtain ⟨hm,hc⟩ := pair_moments h1.1 h1.2 h2.1 h2.2 (x k) (x l) (direction i j k) (direction i j l)
  exact ⟨hm,hc.trans_le (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (direction_opposite i j hkl) (mul_pos ha hb).le))⟩

#print axioms update_sum
#print axioms update_else
#print axioms update_progress
#print axioms direction_opposite
#print axioms update_moments
end Paper1Tail.Pivotal
end
