import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed constants in the probability estimates. Independence is unnecessary. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem eighth_bound {X : Ω → ℝ≥0∞} (hm : AEMeasurable X P) {t : ℝ} (ht : 0 < t)
    (he : (∫⁻ ω, X ω ∂P) ≤ ENNReal.ofReal (t/8)) {D : Set Ω}
    (hd : ∀ᵐ ω ∂P, ω ∈ D → ENNReal.ofReal t ≤ X ω) :
    P D ≤ ENNReal.ofReal (1/8) := by
  have hu : P D ≤ P {ω | ENNReal.ofReal t ≤ X ω} := measure_mono_ae hd
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
  refine (mul_le_mul' (le_refl (ENNReal.ofReal t)) hu).trans ?_
  refine (mul_meas_ge_le_lintegral₀ hm _).trans (he.trans ?_)
  rw [← ENNReal.ofReal_mul ht.le,show t * (1/8) = t/8 by ring]

theorem three_failures {A B C : Set Ω} (ha : P A ≤ ENNReal.ofReal (1/8))
    (hb : P B ≤ ENNReal.ofReal (1/8)) (hc : P C ≤ ENNReal.ofReal (1/8)) :
    (1:ℝ≥0∞)/4 < P (A ∪ B ∪ C)ᶜ := by
  have hu : P (A ∪ B ∪ C) ≤ ENNReal.ofReal (1/8) + ENNReal.ofReal (1/8) + ENNReal.ofReal (1/8) :=
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ha hb)) hc)
  by_contra! ht
  have hv := (measure_univ_le_add_compl (μ:=P) (A ∪ B ∪ C)).trans (add_le_add hu ht)
  rw [measure_univ] at hv
  have h4 : (1:ℝ≥0∞)/4 ≠ ∞ := (ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)).ne
  have h3 : ENNReal.ofReal (1/8) + ENNReal.ofReal (1/8) + ENNReal.ofReal (1/8) ≠ ∞ := by finiteness
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h3,h4⟩) hv
  rw [ENNReal.toReal_add h3 h4,
    ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at he
  norm_num [ENNReal.toReal_div,ENNReal.toReal_ofReal] at he

#print axioms eighth_bound
#print axioms three_failures
end Paper2.Canonical
end
