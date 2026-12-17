import Pilot.Paper1Closure.SamplingNoise
import Pilot.Paper1Closure.CorrectionPool

/-! Mean drift of a uniform correction to a prescribed count. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}

def editLaw (X : Finset S) (k : ℕ) : Finset ↥(pool X k) → ℝ := uniform (edits X k)

def drift (X : Finset S) (k : ℕ) (i : S) : ℝ :=
  if i ∈ pool X k then direction X k * ((edits X k:ℝ) / Fintype.card ↥(pool X k)) else 0

theorem edit_probability (X : Finset S) (hk : k ≤ Fintype.card S) :
    (∀ U, 0 ≤ editLaw X k U) ∧ avg (editLaw X k) (fun _ => 1) = 1 ∧
      ∀ U, editLaw X k U ≠ 0 → (correct X k U).card = k := by
  have h := selection_legal (pool_available X hk)
  exact ⟨h.1,h.2.2.1,fun U hU => correction_count U (Classical.byContradiction fun he => hU (h.2.1 U he))⟩

theorem drift_mean (X : Finset S) (hk : k ≤ Fintype.card S) (i : S) :
    avg (editLaw X k) (fun U => occ i (correct X k U) - occ i X) = drift X k i := by
  have h := selection_legal (pool_available X hk)
  by_cases hi : i ∈ pool X k
  · let j : ↥(pool X k) := ⟨i,hi⟩
    rw [drift,if_pos hi,← h.2.2.2 j]
    unfold avg editLaw
    rw [mul_sum]
    refine sum_congr rfl fun U _ => ?_
    dsimp only
    rw [correction_change,selected_occ,dif_pos hi]
    exact mul_left_comm _ _ _
  · simp [avg,correction_change,selected_occ,drift,hi]

theorem abs_drift (X : Finset S) (k : ℕ) (i : S) :
    |drift X k i| = if i ∈ pool X k then (edits X k:ℝ) / Fintype.card ↥(pool X k) else 0 := by
  have hs : |direction X k| = 1 := by unfold direction; split <;> norm_num
  by_cases hi : i ∈ pool X k
  · rw [drift,if_pos hi,if_pos hi,abs_mul,hs,one_mul,abs_of_nonneg (by positivity)]
  · simp [drift,hi]

theorem drift_mass (X : Finset S) (hk : k ≤ Fintype.card S) :
    (∑ i, |drift X k i|) = |(X.card:ℝ) - k| := by
  have he : univ.filter (fun i => i ∈ pool X k) = pool X k := by ext i; simp
  simp_rw [abs_drift]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,Fintype.card_coe,← edits_abs]
  have h := pool_available X hk
  rw [Fintype.card_coe] at h
  by_cases h0 : (pool X k).card = 0
  · simp [h0,show edits X k = 0 by omega]
  · have hn : ((pool X k).card:ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp

theorem pool_lower (X : Finset S) {α : ℝ} (hl : α * Fintype.card S / 2 ≤ (k:ℝ))
    (hu : (k:ℝ) ≤ (1 - α / 2) * Fintype.card S) :
    α * Fintype.card S / 2 ≤ (Fintype.card ↥(pool X k):ℝ) := by
  rw [Fintype.card_coe]
  by_cases h : k ≤ X.card
  · rw [pool,if_pos h]
    exact hl.trans (by exact_mod_cast h)
  · rw [pool,if_neg h,card_compl,Nat.cast_sub (card_le_univ X)]
    have h' : (X.card:ℝ) < k := by exact_mod_cast (lt_of_not_ge h)
    linarith

theorem drift_bound (X : Finset S) {α : ℝ} (ha : 0 < α) (hS : 0 < Fintype.card S)
    (hl : α * Fintype.card S / 2 ≤ (k:ℝ)) (hu : (k:ℝ) ≤ (1 - α / 2) * Fintype.card S)
    (i : S) : |drift X k i| ≤ 2 * |(X.card:ℝ) - k| / (α * Fintype.card S) := by
  rw [abs_drift,← edits_abs]
  split
  · have hp : 0 < α * (Fintype.card S:ℝ) / 2 := by positivity
    apply le_trans (div_le_div_of_nonneg_left (by positivity) hp (pool_lower X hl hu))
    exact le_of_eq (by field_simp; ring)
  · positivity

#print axioms editLaw
#print axioms drift
#print axioms edit_probability
#print axioms drift_mean
#print axioms abs_drift
#print axioms drift_mass
#print axioms pool_lower
#print axioms drift_bound
end Paper1.Closure
end
