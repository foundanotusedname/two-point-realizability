import Pilot.Paper1Tail.PivotalRadius

/-! Convert dyadic bounds to bounds at every real threshold. -/
open MeasureTheory Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Pivotal

theorem choose_scale {t : ℝ} (ht : 8 ≤ t) :
    ∃ k, 4 * (scale k : ℝ) ≤ t ∧ 1+t ≤ 9 * (scale k : ℝ) := by
  obtain ⟨k,ha,hb⟩ := exists_nat_pow_near (show 1 ≤ t / 8 by linarith) (by norm_num : (1:ℝ) < 2)
  have hs : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  refine ⟨k,?_⟩
  simp only [scale,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_succ] at hb ⊢
  constructor <;> linarith

theorem dyadic_to_real (d : ℕ) (F : ℝ → ℝ) (hf : Antitone F) (hb : ∀ t, 0 ≤ t → F t ≤ 1)
    (hs : ∀ k, F (4 * (scale k:ℝ)) ≤ (4:ℝ)^d / (scale k:ℝ)^d)
    {t : ℝ} (ht : 0 ≤ t) : F t ≤ (36:ℝ)^d/(1+t)^d := by
  by_cases h : 8 ≤ t
  · obtain ⟨k,ha,hb'⟩ := choose_scale h
    refine (hf ha).trans ((hs k).trans ?_)
    have hk : 0 < (scale k:ℝ) := by exact_mod_cast scale_pos k
    rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · refine (hb t ht).trans ?_
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem radius_tail (d : ℕ) {φ : ℝ} (hφ : 0 ≤ φ ∧ φ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (source d).real {ω | t < (radius φ ω:ℝ)} ≤ (36:ℝ)^d/(1+t)^d := by
  refine dyadic_to_real d (fun r => (source d).real {ω | r < (radius φ ω:ℝ)}) ?_ ?_ ?_ ht
  · intro a b hab
    exact measureReal_mono (fun _ h => lt_of_le_of_lt hab h)
  · intro a _
    exact (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  · intro k
    refine (measureReal_mono ?_).trans (radius_dyadic d hφ k)
    intro ω h
    change 4 * (scale k : ℝ) < (radius φ ω : ℝ) at h
    change 4 * scale k < radius φ ω
    exact_mod_cast h

#print axioms choose_scale
#print axioms dyadic_to_real
#print axioms radius_tail
end Paper1Tail.Pivotal
end
