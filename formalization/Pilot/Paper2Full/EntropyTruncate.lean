import Pilot.Paper2Full.EntropyTest

/-! Bounded dual tests for relative entropy, including at a vanishing density. -/
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 350000

def clampRatio (b r : ℝ) : ℝ := max (1/b) (min b r)

theorem clamp_bounds {b : ℝ} (hb : 1 ≤ b) (r : ℝ) :
    1/b ≤ clampRatio b r ∧ clampRatio b r ≤ b := by
  have h : 0 < b := by linarith
  exact ⟨le_max_left _ _,max_le ((div_le_self zero_le_one hb).trans hb) (min_le_left _ _)⟩

theorem clamp_positive {b : ℝ} (hb : 1 ≤ b) (r : ℝ) : 0 < clampRatio b r :=
  lt_of_lt_of_le (one_div_pos.mpr (by linarith)) (clamp_bounds hb r).1

def dualValue (b r : ℝ) := r * log (clampRatio b r) - (clampRatio b r - 1)

theorem dual_nonneg {b : ℝ} (hb : 1 ≤ b) (r : ℝ) : 0 ≤ dualValue b r := by
  have h := clamp_positive hb r
  have hh := klFun_nonneg h.le
  rw [klFun_apply] at hh
  have hl := div_le_self (show (0:ℝ) ≤ 1 by norm_num) hb
  unfold dualValue
  rcases le_total r (1/b) with hr|hr
  · have he : clampRatio b r = 1/b := max_eq_left ((min_le_right _ _).trans hr)
    have hm := mul_le_mul_of_nonpos_right (hr.trans_eq he.symm)
      (log_nonpos h.le (he.trans_le hl))
    linarith
  rcases le_total r b with hr'|hr'
  · have he : clampRatio b r = r := by rw [clampRatio,min_eq_right hr',max_eq_right hr]
    rw [he] at hh ⊢
    linarith
  · have he : clampRatio b r = b := by rw [clampRatio,min_eq_left hr',max_eq_right (hl.trans hb)]
    have hm := mul_le_mul_of_nonneg_right (he.trans_le hr')
      (log_nonneg (hb.trans_eq he.symm))
    linarith

theorem dual_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => dualValue ((n:ℝ)+1) r) atTop (𝓝 (klFun r)) := by
  have hb : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    intro n
    exact le_add_of_nonneg_right zero_le_one
  have hinv : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div] using hb.inv_tendsto_atTop
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [klFun_zero]
    apply (show Tendsto (fun n : ℕ => 1-1/((n:ℝ)+1)) atTop (𝓝 1) by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hinv).congr'
    filter_upwards with n
    have hp : 0 < (n:ℝ)+1 := by positivity
    simp only [dualValue,clampRatio,min_eq_right hp.le,max_eq_left (one_div_pos.mpr hp).le,zero_mul]
    ring
  · apply tendsto_const_nhds.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop r), hinv.eventually (gt_mem_nhds h)] with n hn hl
    change r ≤ (n:ℝ)+1 at hn
    change 1/((n:ℝ)+1) < r at hl
    rw [klFun_apply,dualValue,clampRatio,min_eq_right hn,max_eq_right hl.le]
    ring

#print axioms clampRatio
#print axioms clamp_bounds
#print axioms clamp_positive
#print axioms dualValue
#print axioms dual_nonneg
#print axioms dual_limit
end Paper2.Rare
end
