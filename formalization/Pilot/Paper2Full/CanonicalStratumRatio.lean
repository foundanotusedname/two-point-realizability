import Pilot.Paper2Full.CanonicalDeleteLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A negative pair mean forces a quadratic lower bound for the logarithm
of a single stratum normalizer. The estimate is uniform in the count once
it is above a fixed positive multiple of the volume. -/
open MeasureTheory Real Paper2.FiniteGNZ Paper2.WindowGNZ Filter
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1500000

theorem large_count_exponent {a b r L C V N H : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hL : 0 ≤ L) (_hV : 0 < V) (hN : r * V ≤ N) (hN' : 1 ≤ N)
    (hH : H ≤ b) (hlog : log V + log C + L/r + b + log 4 ≤ a * (r*V - 1)/2) :
    log 4 + L*V + N*(log V + log C) ≤ -(N*(N-1)/2 * (-a) + N*H) := by
  have hn : 0 ≤ N := zero_le_one.trans hN'
  have h1 : L * V ≤ N * (L/r) := by
    rw [← mul_div_assoc,le_div_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_left hN hL]
  have h2 : log 4 ≤ N * log 4 := le_mul_of_one_le_left (log_nonneg (by norm_num)) hN'
  have h3 : log V + log C + L/r + b + log 4 ≤ a * (N - 1)/2 :=
    hlog.trans (by gcongr)
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hn,mul_le_mul_of_nonneg_left hH hn]

theorem stratum_ratio {a b r L C V H Z : ℝ} {n : ℕ} (ha : 0 < a) (hr : 0 < r)
    (hL : 0 ≤ L) (hV : 0 < V) (hC : 0 < C) (hN : r * V ≤ n) (hN' : 1 ≤ (n:ℝ))
    (hH : H ≤ b) (hlog : log V + log C + L/r + b + log 4 ≤ a * (r*V - 1)/2)
    (hz : exp (-((n:ℝ)*(n-1)/2 * (-a) + n*H)) ≤ C^n * Z) :
    4 * (exp (L*V) * V^n) ≤ Z := by
  have ht := (Real.exp_le_exp.mpr (large_count_exponent ha hr hL hV hN hN' hH hlog)).trans hz
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4),Real.exp_nat_mul,
    Real.exp_add,Real.exp_log hV,Real.exp_log hC,mul_pow] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hC n)
  exact le_trans (le_of_eq (by ring)) ht

variable {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {n : ℕ}
  {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞}

theorem count_test_upper (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (h0 : 0 < countZ μ u K n) (ht : countZ μ u K n ≠ ∞)
    (F : (Fin n → E) → ℝ≥0∞) {B : ℝ≥0∞}
    (hb : ∀ᵐ x ∂tuples μ n, weight u K x * F x ≤ B)
    (hz : 4 * (B * (μ Set.univ)^n) ≤ countZ μ u K n) :
    (∫⁻ x, F x ∂countLaw μ u K n) ≤ 1/4 := by
  have hvol : tuples μ n Set.univ = (μ Set.univ)^n := by
    rw [tuples,Measure.pi_univ]
    simp
  have hle : (∫⁻ x, weight u K x * F x ∂tuples μ n) ≤ B * (μ Set.univ)^n := by
    refine (lintegral_mono_ae hb).trans_eq ?_
    rw [lintegral_const,hvol]
  rw [count_test hu hK ht]
  apply (ENNReal.mul_le_mul_left h0.ne' ht).mp
  rw [← mul_assoc,ENNReal.mul_inv_cancel h0.ne' ht,one_mul,one_div]
  refine hle.trans ?_
  rw [← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),mul_comm]
  exact hz

#print axioms large_count_exponent
#print axioms stratum_ratio
#print axioms count_test_upper
end Paper2.Canonical
end
