import Pilot.Paper1Tail.PlanarGeometric
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! The exit and geometry costs need not be independent. The given
conditional exit estimate is multiplied by each geometry event before
summing the scales. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Paper1Tail.Planar
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem union_real (A : ℕ → Set Ω) (hs : Summable (fun j => μ.real (A j))) :
    μ.real (⋃ j, A j) ≤ ∑' j, μ.real (A j) := by
  have h : μ (⋃ j, A j) ≤ ENNReal.ofReal (∑' j, μ.real (A j)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact measure_iUnion_le A
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg))

theorem radius_scale {C : ℝ} (hC : 1 ≤ C) (k : ℕ) (A : ℕ → Set Ω) (W : ℕ → Set Ω)
    (h₁ : ∀ j, μ.real (A j ∩ W j) ≤ 256 * penalty j * μ.real (W j))
    (h₂ : ∀ j, μ.real (W j) ≤ C * ((100:ℝ)^j / 100^k)^4) :
    μ.real (⋃ j, A j ∩ W j) ≤ 3 * (256 * C * penalty k) := by
  have h₀ : 0 ≤ 256*C := by linarith
  have hp (j) := mul_nonneg (by norm_num : (0:ℝ) ≤ 256) (penalty_pos j).le
  have ha (j) : μ.real (A j ∩ W j) ≤ 256*C*penalty j := by
    have h : μ.real (W j) ≤ C := (measureReal_mono (subset_univ _)).trans
      (measureReal_univ_eq_one.trans_le hC)
    exact (h₁ j).trans ((mul_le_mul_of_nonneg_left h (hp j)).trans_eq (by ring))
  have hb (j) : μ.real (A j ∩ W j) ≤ 256*C*penalty j*((100:ℝ)^j / 100^k)^4 := by
    exact (h₁ j).trans ((mul_le_mul_of_nonneg_left (h₂ j) (hp j)).trans_eq (by ring))
  obtain ⟨hs,ht⟩ := two_sided_scale h₀ k (fun j => μ.real (A j ∩ W j))
    (fun _ => measureReal_nonneg) ha hb
  exact (union_real (fun j => A j ∩ W j) hs).trans ht

theorem radius_tail {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (J : Ω → ℕ) (W : ℕ → Ω → ℝ)
    (R : Ω → ℝ) (hr : ∀ᵐ ω ∂μ, ∃ j ≤ J ω, R ω ≤ W j ω)
    (hexit : ∀ j t, μ.real ({ω | j ≤ J ω} ∩ {ω | t < W j ω}) ≤
      256 * penalty j * μ.real {ω | t < W j ω})
    (hbudget : ∀ j t, 0 < t → μ.real {ω | t < W j ω} ≤ C * (B*100^j/t)^4)
    {t : ℝ} (ht : 0 ≤ t) : μ.real {ω | t < R ω} ≤ 3*(256*C)*(101*B)^2/(1+t)^2 := by
  have hB' : 0 < B := by linarith
  have hC' : 0 < C := by linarith
  by_cases h : B ≤ t
  · obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hB').mpr h) (by norm_num : (1:ℝ)<100)
    have hh : 0 < t := hB'.trans_le h
    have h₁ : B*100^k ≤ t := by simpa [mul_comm] using (le_div_iff₀ hB').mp hk
    have h₂ : 1+t ≤ 101*B*100^k := by
      have hx := (div_lt_iff₀ hB').mp hk'
      rw [pow_succ] at hx
      nlinarith [one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 100) (n:=k))]
    let A (j : ℕ) := {ω | j ≤ J ω}
    let D (j : ℕ) := {ω | t < W j ω}
    have hu : {ω | t < R ω} ≤ᵐ[μ] ⋃ j, A j ∩ D j := by
      filter_upwards [hr] with ω hω
      obtain ⟨j,hj,hj'⟩ := hω
      exact fun hω' => mem_iUnion.mpr ⟨j,hj,lt_of_lt_of_le hω' hj'⟩
    have hd (j) : μ.real (D j) ≤ C*((100:ℝ)^j/100^k)^4 := by
      refine (hbudget j t hh).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC'.le)
      rw [div_le_div_iff₀ hh (by positivity)]
      exact (show B*100^j*100^k = (100:ℝ)^j*(B*100^k) by ring).trans_le
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
    have hm : μ.real {ω | t < R ω} ≤ μ.real (⋃ j, A j ∩ D j) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu)
    refine hm.trans ((radius_scale hC k A D (fun j => hexit j t) hd).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    have hp := penalty_pos k
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity : 0 ≤ 3*(256*C*penalty k))).trans_eq ?_
    rw [mul_pow]
    linear_combination 3*(256*C)*(101*B)^2 * penalty_cancel k
  · refine (measureReal_mono (subset_univ _)).trans (measureReal_univ_eq_one.trans_le ?_)
    rw [one_le_div (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+t ≤ 101*B) 2).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))

#print axioms union_real
#print axioms radius_scale
#print axioms radius_tail
end Paper1Tail.Planar
end
