import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Lower bounds for relative entropy by sums of local tests. -/
open MeasureTheory InformationTheory Real
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X I : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]

theorem exp_dual {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    r*t - (exp t - 1) ≤ klFun r := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,klFun_zero,zero_mul]
    linarith [exp_pos t]
  have hi := klFun_nonneg (div_nonneg hr (exp_pos t).le)
  rw [klFun_apply, log_div h.ne' (exp_pos t).ne',log_exp] at hi
  have he := mul_nonneg hi (exp_pos t).le
  rw [sub_mul,add_mul,mul_right_comm (r/exp t),div_mul_cancel₀ _ (exp_pos t).ne'] at he
  rw [klFun_apply]
  linarith

theorem entropy_test {f : X → ℝ} (hf : Integrable f P)
    (he : Integrable (fun x => exp (f x)) Q) :
    ENNReal.ofReal ((∫ x, f x ∂P) - ((∫ x, exp (f x) ∂Q) - 1)) ≤ klDiv P Q := by
  by_cases ht : klDiv P Q = ∞
  · rw [ht]; exact le_top
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp ht
  have hr : Integrable (fun x => (P.rnDeriv Q x).toReal * f x) Q :=
    (integrable_rnDeriv_smul_iff ha).mpr hf
  have hm : (∫ x, (P.rnDeriv Q x).toReal * f x ∂Q) = ∫ x, f x ∂P := integral_rnDeriv_smul ha
  have h1 : Integrable (fun x => exp (f x) - 1) Q := he.sub (integrable_const _)
  have h2 := (integrable_klFun_rnDeriv_iff ha).mpr hi
  have hh := integral_mono (show Integrable
    (fun x => (P.rnDeriv Q x).toReal * f x - (exp (f x) - 1)) Q from hr.sub h1) h2
      (fun x => exp_dual ENNReal.toReal_nonneg (f x))
  rw [integral_sub hr h1,hm,integral_sub he (integrable_const _), integral_const,
    show Q.real Set.univ = 1 by simp,one_smul] at hh
  rw [klDiv_eq_integral_klFun,if_pos ⟨ha,hi⟩]
  exact ENNReal.ofReal_le_ofReal hh

/-- A product Laplace transform for the reference law suffices.
The first law may have arbitrary dependence between the tests. -/
theorem entropy_sum (A : Finset I) {f : I → X → ℝ} {a : ℝ}
    (hf : ∀ i ∈ A, Integrable (f i) P) (hm : ∀ i ∈ A, (∫ x, f i x ∂P) = a)
    (he : Integrable (fun x => exp (∑ i ∈ A, f i x)) Q)
    (h1 : (∫ x, exp (∑ i ∈ A, f i x) ∂Q) ≤ 1) :
    ENNReal.ofReal (A.card * a) ≤ klDiv P Q := by
  have ht := entropy_test (integrable_finset_sum A hf) he
  rw [integral_finset_sum A hf,Finset.sum_congr rfl hm,Finset.sum_const,nsmul_eq_mul] at ht
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ht
  linarith

theorem bernoulli_gap {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hne : p ≠ q) : 0 < p*log (p/q)+(1-p)*log ((1-p)/(1-q)) := by
  have hpos : 0 < klFun (p/q) := by
    have h := (div_pos hp hq).le
    exact lt_of_le_of_ne (klFun_nonneg h) (fun he => hne ((div_eq_one_iff_eq hq.ne').mp
      ((klFun_eq_zero_iff h).mp he.symm)))
  have hnon := klFun_nonneg (div_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr hq'.le))
  have he := add_pos_of_pos_of_nonneg (mul_pos hpos hq) (mul_nonneg hnon (sub_pos.mpr hq').le)
  simp only [klFun_apply,sub_mul,add_mul,one_mul,mul_right_comm (p/q) _ q,
    mul_right_comm ((1-p)/(1-q)) _ (1-q),div_mul_cancel₀ _ hq.ne',
    div_mul_cancel₀ _ (sub_pos.mpr hq').ne'] at he
  linarith

#print axioms exp_dual
#print axioms entropy_test
#print axioms entropy_sum
#print axioms bernoulli_gap
end Paper2.Rare
end
