import Pilot.Paper2Full.WindowWeight
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Suppression of the positive energy by the actual exponential weight.
All quantities can take infinite values before the estimate. -/
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ

theorem real_suppression (a b : ℝ) : exp (b-a) * a ≤ exp (b-a) * b + 1 := by
  have h : a-b ≤ exp (a-b) := by linarith [add_one_le_exp (a-b)]
  have h1 := mul_le_mul_of_nonneg_left h (exp_pos (b-a)).le
  rw [← exp_add,show b-a+(a-b) = 0 by ring,exp_zero] at h1
  linarith

theorem suppression (z a b : ℝ≥0∞) :
    z * factor a b * a ≤ z * factor a b * b + z := by
  by_cases ha : a = ∞
  · simp [ha,factor]
  by_cases hb : b = ∞
  · simp [hb,factor]
  have h := ENNReal.ofReal_le_ofReal (real_suppression a.toReal b.toReal)
  rw [ENNReal.ofReal_add (mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg) zero_le_one,
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_toReal ha,ENNReal.ofReal_toReal hb,ENNReal.ofReal_one] at h
  have h1 := mul_le_mul_left' h z
  rw [mul_add,mul_one,← mul_assoc,← mul_assoc] at h1
  simpa only [factor,ha,hb,false_or,if_false] using h1

theorem positive_moment_finite {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ≥0∞} {z : ℝ≥0∞} (hz : z ≠ ∞)
    (ha : Measurable A) (hb : Measurable B)
    (hf : (∫⁻ ω, z * factor (A ω) (B ω) * B ω ∂P) ≠ ∞) :
    (∫⁻ ω, z * factor (A ω) (B ω) * A ω ∂P) ≠ ∞ := by
  have hm : Measurable (fun ω => z * factor (A ω) (B ω) * B ω) :=
    (measurable_const.mul (factor_meas.comp (ha.prodMk hb))).mul hb
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (μ:=P) fun ω => suppression z (A ω) (B ω)) ?_)
  rw [lintegral_add_left hm,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_lt_top.mpr ⟨hf.lt_top,hz.lt_top⟩

theorem remove_lower_density {E : Type} [MeasurableSpace E] {μ : Measure E}
    {w g : E → ℝ≥0∞} (hw : Measurable w) {c : ℝ≥0∞} (hc : c ≠ 0) (hg : ∀ᵐ u ∂μ, c ≤ g u)
    (hf : (∫⁻ u, w u * g u ∂μ) ≠ ∞) : (∫⁻ u, w u ∂μ) ≠ ∞ := by
  have hle : (∫⁻ u, w u * c ∂μ) ≤ ∫⁻ u, w u * g u ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hg] with u hu using mul_le_mul_left' hu (w u)
  rw [lintegral_mul_const _ hw] at hle
  intro h
  rw [h,ENNReal.top_mul hc] at hle
  exact hf (top_unique hle)

#print axioms real_suppression
#print axioms suppression
#print axioms positive_moment_finite
#print axioms remove_lower_density
end Paper2.WindowGNZ
end
