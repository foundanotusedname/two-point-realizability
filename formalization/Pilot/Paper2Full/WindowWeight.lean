import Pilot.Paper2Full.WindowFill
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Positive and negative energy sums are kept separate. The extension by
zero on infinite negative sum is immaterial once its first moment is finite. -/
open MeasureTheory Real Paper2.FiniteGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.WindowGNZ
variable {E : Type} [MeasurableSpace E]

def factor (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = ∞ ∨ b = ∞ then 0 else ENNReal.ofReal (exp (b.toReal - a.toReal))

theorem factor_meas : Measurable (Function.uncurry factor) := by
  have h1 : MeasurableSet {x : ℝ≥0∞ × ℝ≥0∞ | x.1 = ∞} := measurable_fst (measurableSet_singleton ∞)
  have h2 : MeasurableSet {x : ℝ≥0∞ × ℝ≥0∞ | x.2 = ∞} := measurable_snd (measurableSet_singleton ∞)
  exact Measurable.ite (h1.union h2) measurable_const
    (measurable_snd.ennreal_toReal.sub measurable_fst.ennreal_toReal).exp.ennreal_ofReal

theorem factor_add (a b c d : ℝ≥0∞) :
    factor (a+c) (b+d) = factor a b * factor c d := by
  by_cases ha : a = ∞
  · simp [ha,factor]
  by_cases hb : b = ∞
  · simp [hb,factor]
  by_cases hc : c = ∞
  · simp [hc,factor]
  by_cases hd : d = ∞
  · simp [hd,factor]
  have hac := ENNReal.add_ne_top.mpr ⟨ha,hc⟩
  have hbd := ENNReal.add_ne_top.mpr ⟨hb,hd⟩
  simp only [factor,ha,hb,hc,hd,hac,hbd,false_or,if_false,ENNReal.toReal_add ha hc,
    ENNReal.toReal_add hb hd]
  rw [show b.toReal + d.toReal - (a.toReal + c.toReal) =
      b.toReal - a.toReal + (d.toReal - c.toReal) by ring,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem factor_sum {ι : Type} (s : Finset ι) (A B : ι → ℝ≥0∞) :
    factor (∑ i ∈ s, A i) (∑ i ∈ s, B i) = ∏ i ∈ s, factor (A i) (B i) := by
  induction s using Finset.induction_on with
  | empty => simp [factor]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,factor_add,ih]

def field (p q : E → E → ℝ≥0∞) (ξ : Measure E) (a : E) : ℝ≥0∞ :=
  factor (∫⁻ y, p a y ∂ξ) (∫⁻ y, q a y ∂ξ)

def interaction (p q : E → E → ℝ≥0∞) (a b : E) := factor (p a b) (q a b)

theorem field_split {p q : E → E → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hq : Measurable (Function.uncurry q)) (η : Measure E) (n : ℕ) (x : Fin n → E) (a : E) :
    field p q (fill η x) a = insertion (field p q η) (interaction p q) a x := by
  have hm : Measurable (p a) := hp.comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (q a) := hq.comp (measurable_const.prodMk measurable_id)
  simp only [field,fill,lintegral_add_measure,lintegral_finset_sum_measure,lintegral_dirac' _ hm,
    lintegral_dirac' _ hn,factor_add,factor_sum,insertion,interaction]

#print axioms factor_meas
#print axioms factor_add
#print axioms factor_sum
#print axioms field_split
end Paper2.WindowGNZ
end
