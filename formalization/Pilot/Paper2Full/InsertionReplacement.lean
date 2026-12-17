import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-! Cost of replacing the conditional insertion field by its mean in a
bounded test. All integrability assertions are derived before subtraction. -/
open MeasureTheory Set
noncomputable section
namespace Paper2.Insertion
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : Measure E} {F : Ω → ℝ} {L : E → Ω → ℝ} {ρ B : ℝ}

theorem test_replacement (hf : Measurable F) (hb : ∀ᵐ z ∂P, |F z| ≤ 1)
    {l : Ω → ℝ} (hi : Integrable l P) (ρ : ℝ) :
    |(∫ z, F z * l z ∂P) - ρ * (∫ z, F z ∂P)| ≤ ∫ z, |l z - ρ| ∂P := by
  have hF : Integrable F P := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)
  have hfl : Integrable (fun z => F z * l z) P := by
    refine hi.abs.mono' (hf.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hz
  rw [← integral_const_mul,← integral_sub hfl (hF.const_mul ρ),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.sub (integrable_const ρ)).abs
  filter_upwards [hb] with z hz
  change ‖F z * l z - ρ * F z‖ ≤ |l z - ρ|
  rw [mul_comm ρ,← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hz

theorem integrated_replacement (hf : Measurable F) (hb : ∀ᵐ z ∂P, |F z| ≤ 1)
    (hl : Measurable (Function.uncurry L)) (hi : ∀ᵐ x ∂m, Integrable (L x) P)
    (he : ∀ᵐ x ∂m, (∫ z, |L x z - ρ| ∂P) ≤ B) {a : E → ℝ} (ha : Integrable a m) :
    |(∫ x, a x * (∫ z, F z * L x z ∂P) ∂m) - ρ * (∫ x, a x ∂m) * (∫ z, F z ∂P)| ≤
      (∫ x, |a x| ∂m) * B := by
  let c := ρ * (∫ z, F z ∂P)
  let H := fun x => ∫ z, F z * L x z ∂P
  have hm : AEStronglyMeasurable H m :=
    ((hf.comp measurable_snd).mul hl).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂m, ‖a x * (H x - c)‖ ≤ |a x| * B := by
    filter_upwards [hi,he] with x h1 h2
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left ((test_replacement hf hb h1 ρ).trans h2) (abs_nonneg _)
  have ht : Integrable (fun x => a x * (H x - c)) m :=
    (ha.abs.mul_const B).mono' (ha.aestronglyMeasurable.mul (hm.sub aestronglyMeasurable_const)) hbound
  have eq : (fun x => a x * H x) = (fun x => a x * (H x - c) + a x * c) := by
    funext x
    rw [mul_sub,sub_add_cancel]
  change |(∫ x, a x * H x ∂m) - _| ≤ _
  rw [eq,integral_add ht (ha.mul_const c),integral_mul_const,
    show ρ * (∫ x, a x ∂m) * (∫ z, F z ∂P) = (∫ x, a x ∂m) * c by unfold c; ring,
    add_sub_cancel_right,← Real.norm_eq_abs,← integral_mul_const]
  exact norm_integral_le_of_norm_le (ha.abs.mul_const B) hbound

#print axioms test_replacement
#print axioms integrated_replacement
end Paper2.Insertion
end
