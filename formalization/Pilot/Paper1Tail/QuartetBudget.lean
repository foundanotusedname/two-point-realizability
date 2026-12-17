import Pilot.Paper1Tail.QuartetRates
import Pilot.Paper1Tail.QuartetIntervals

/-! An integer observation radius determined by just the mark at the queried site.
Zero and negative marks cannot carry a role at any scale. -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace Paper1Tail.Request
variable {K d : ℕ} {t s r : ℝ}

def enough (d K : ℕ) (t : ℝ) (n : ℕ) : Prop := 0 < t → (K:ℝ) ≤ t * ((n:ℝ)+1)^d

theorem enough_exists (hd : 0 < d) (K : ℕ) (t : ℝ) : ∃ n, enough d K t n := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((K:ℝ)/t)
  refine ⟨n,fun ht => ?_⟩
  have h : (K:ℝ) < (n:ℝ)*t := (div_lt_iff₀ ht).mp hn
  have hi := le_self_pow₀ (show 1 ≤ (n:ℝ)+1 by simp) hd.ne'
  rw [mul_comm]
  exact h.le.trans (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ) ≤ ((n:ℝ)+1)^d) ht.le)

def depth (hd : 0 < d) (K : ℕ) (t : ℝ) := Nat.find (enough_exists hd K t)

def reach (hd : 0 < d) (K : ℕ) (t : ℝ) : ℕ := 8 * (depth hd K t + 1) + 3

theorem depth_meas (hd : 0 < d) (K : ℕ) : Measurable (depth hd K) := by
  have hm (j : ℕ) : MeasurableSet {t | enough d K t j} := by
    simp only [enough,imp_iff_not_or]
    exact (measurableSet_lt measurable_const measurable_id).compl.union
      (measurableSet_le measurable_const (measurable_id.mul measurable_const))
  apply measurable_to_countable'
  intro n
  have he : {t | depth hd K t = n} = {t | enough d K t n} ∩
      ⋂ j : ℕ, ⋂ _ : j < n, {t | enough d K t j}ᶜ := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
    exact Nat.find_eq_iff (enough_exists hd K t)
  change MeasurableSet {t | depth hd K t = n}
  rw [he]
  exact (hm n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)

theorem reach_meas (hd : 0 < d) (K : ℕ) : Measurable (reach hd K) :=
  (measurable_of_countable (fun n : ℕ => 8 * (n+1) + 3)).comp (depth_meas hd K)

theorem role_scale (hd : 0 < d) {c : Fin K} {i : Fin 5} (hs : 0 < s)
    (h : t ∈ role c (width d s) i) : 8*s + 3 ≤ (reach hd K t:ℝ) := by
  have hw := width_pos d hs
  have hr := colour_range c hw.le (role_colour c i hw.le h)
  have hk : 0 < K := Nat.zero_lt_of_lt c.isLt
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hr.1
  have hb : (K:ℝ) ≤ t * ((depth hd K t:ℝ)+1)^d := Nat.find_spec (enough_exists hd K t) ht
  have hu := hr.2
  rw [width,← mul_div_assoc,lt_div_iff₀ (by positivity)] at hu
  have hh : s ≤ (depth hd K t:ℝ)+1 := by
    by_contra! hn
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (depth hd K t:ℝ)+1)
      (show (depth hd K t:ℝ)+1 ≤ 13*s by linarith) d
    linarith [mul_le_mul_of_nonneg_left hp ht.le]
  unfold reach
  push_cast
  linarith

theorem reach_large (hd : 0 < d) (hr : 11 ≤ r) (h : r < (reach hd K t:ℝ)) :
    t ∈ Set.Ico 0 ((K:ℝ)*20^d / (1+r)^d) := by
  have he : depth hd K t ≠ 0 := by
    intro hz
    simp [reach,hz] at h
    linarith
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero he
  have hl : m < Nat.find (enough_exists hd K t) := by change m < depth hd K t; omega
  have hn : ¬enough d K t m := Nat.find_min (enough_exists hd K t) hl
  unfold enough at hn
  push_neg at hn
  have ht := hn.1
  refine ⟨ht.le,?_⟩
  have hp : 0 < 1+r := by linarith
  rw [lt_div_iff₀ (by positivity)]
  rw [reach,hm] at h
  push_cast at h
  have hb := pow_le_pow_left₀ hp.le (show 1+r ≤ ((m:ℝ)+1)*20 by linarith) d
  refine (mul_le_mul_of_nonneg_left hb ht.le).trans_lt ?_
  rw [mul_pow,← mul_assoc]
  exact mul_lt_mul_of_pos_right hn.2 (by positivity)

#print axioms enough_exists
#print axioms depth_meas
#print axioms reach_meas
#print axioms role_scale
#print axioms reach_large
end Paper1Tail.Request
end
