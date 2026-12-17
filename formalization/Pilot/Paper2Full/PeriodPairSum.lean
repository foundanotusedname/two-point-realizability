import Pilot.Paper2Full.PeriodTuple

/-! Reindexing ordered pairs on a finite visible part of a locally finite set. -/
open Set
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2200000
variable {d : Type} [Fintype d]

theorem observable_two_sum (X : Set (d → ℝ)) {K : Set (d → ℝ)} (hx : (X ∩ K).Finite)
    (f : (Fin 2 → d → ℝ) → ℝ) (hf : ∀ p, f p ≠ 0 → ∀ i, p i ∈ K) :
    observable f X = (∑ x ∈ hx.toFinset, ∑ y ∈ hx.toFinset, f ![x,y]) -
      ∑ x ∈ hx.toFinset, f ![x,x] := by
  classical
  let e := (finTwoArrowEquiv (d → ℝ)).symm
  let G (p : Fin 2 → d → ℝ) := if Function.Injective p ∧ (∀ i, p i ∈ X) then f p else 0
  have hinj (p : (d → ℝ) × (d → ℝ)) : Function.Injective (e p) ↔ p.1 ≠ p.2 := by
    constructor
    · intro h he
      exact (by decide : (0 : Fin 2) ≠ 1) (h (show e p 0 = e p 1 from he))
    · intro h i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (h he)
      · exact False.elim (h he.symm)
      · rfl
  let S := hx.toFinset
  have hs : (∑' p, G (e p)) = ∑ p ∈ S ×ˢ S, G (e p) := by
    apply tsum_eq_sum
    intro p hp
    unfold G
    split_ifs with h
    · by_contra hn
      exact hp (Finset.mem_product.mpr ⟨hx.mem_toFinset.mpr ⟨h.2 0,hf _ hn 0⟩,
        hx.mem_toFinset.mpr ⟨h.2 1,hf _ hn 1⟩⟩)
    · rfl
  have hstart : observable f X = ∑' p, G p := by
    unfold observable
    apply tsum_congr
    intro p
    by_cases hp : Function.Injective p ∧ (∀ i, p i ∈ X)
    · simp only [G,if_pos hp]
    · simp only [G,if_neg hp]
  rw [hstart,← e.tsum_eq G,hs,Finset.sum_product,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hxs => ?_
  have hxS : x ∈ S := hxs
  have hd : (∑ y ∈ S, if x = y then f ![x,x] else 0) = f ![x,x] := by simp [hxS]
  change (∑ y ∈ S, G (e (x,y))) = (∑ y ∈ S, f ![x,y]) - f ![x,x]
  rw [← hd,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hys => ?_
  have hm : ∀ i, e (x,y) i ∈ X := by
    intro i
    fin_cases i
    · exact (hx.mem_toFinset.mp hxs).1
    · exact (hx.mem_toFinset.mp hys).1
  simp only [G,hinj,hm,implies_true,and_true]
  by_cases h : x = y
  · subst y
    simp
  · simp only [if_pos h,if_neg h,sub_zero]
    rfl

#print axioms observable_two_sum
end Paper2.Period
