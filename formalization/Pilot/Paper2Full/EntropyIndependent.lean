import Pilot.Paper2Full.EntropyTest
import Mathlib.Probability.Integration

/-! Independent reference tests multiply. Their expectations under the target
need no independence. -/
open MeasureTheory InformationTheory Real ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X I : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
theorem exp_independent (A : Finset I) {f : I → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f Q)
    (hm : ∀ i ∈ A, Integrable (fun x => exp (f i x)) Q)
    (he : ∀ i ∈ A, (∫ x, exp (f i x) ∂Q) = 1) :
    Integrable (fun x => exp (∑ i ∈ A, f i x)) Q ∧ (∫ x, exp (∑ i ∈ A, f i x) ∂Q) = 1 := by
  let G := fun i x => ENNReal.ofReal (exp (f i x))
  have hg : ∀ i, Measurable (G i) := fun i => (hf i).exp.ennreal_ofReal
  have hind : iIndepFun G Q := hi.comp (fun _ t => ENNReal.ofReal (exp t))
    (fun _ => measurable_id.exp.ennreal_ofReal)
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun A G hind hg
  have hmean (i : I) (h : i ∈ A) : (∫⁻ x, G i x ∂Q) = 1 := by
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hm i h) (ae_of_all _ fun _ => (exp_pos _).le),
      he i h,ENNReal.ofReal_one]
  rw [Finset.prod_congr rfl hmean,Finset.prod_const_one] at hprod
  have eq : (fun x => ENNReal.ofReal (exp (∑ i ∈ A, f i x))) = (fun x => ∏ i ∈ A, G i x) := by
    funext x
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le)]
  rw [← eq] at hprod
  have hx : Measurable (fun x => exp (∑ i ∈ A, f i x)) :=
    (Finset.measurable_sum A (fun i _ => hf i)).exp
  have hn : ∀ᵐ x ∂Q, 0 ≤ exp (∑ i ∈ A, f i x) := ae_of_all _ fun _ => (exp_pos _).le
  have hj := (lintegral_ofReal_ne_top_iff_integrable hx.aestronglyMeasurable hn).mp
    (by rw [hprod]; exact ENNReal.one_ne_top)
  refine ⟨hj,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj hn] at hprod
  exact (ENNReal.ofReal_eq_one.mp hprod)

theorem entropy_independent (A : Finset I) {f : I → X → ℝ} {a : ℝ}
    (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f Q)
    (hm : ∀ i ∈ A, Integrable (fun x => exp (f i x)) Q)
    (he : ∀ i ∈ A, (∫ x, exp (f i x) ∂Q) = 1)
    (hp : ∀ i ∈ A, Integrable (f i) P) (ha : ∀ i ∈ A, (∫ x, f i x ∂P) = a) :
    ENNReal.ofReal (A.card * a) ≤ klDiv P Q := by
  obtain ⟨h1,h2⟩ := exp_independent A hf hi hm he
  exact entropy_sum A hp ha h1 h2.le

#print axioms exp_independent
#print axioms entropy_independent
end Paper2.Rare
end
