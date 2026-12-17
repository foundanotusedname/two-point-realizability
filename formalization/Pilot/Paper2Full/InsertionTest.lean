import Pilot.Paper2Full.InsertionReplacement
import Pilot.Paper2Full.CostBound

/-! The scalar insertion cost controls the full tilted linear statistic
in the GNZ test. No independence of the test and the field is assumed. -/
open MeasureTheory Real Filter
noncomputable section
namespace Paper2.Insertion
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : Measure E} {X : Ω → ℝ} {L : E → Ω → ℝ}
    {ρ δ t : ℝ} {v f : E → ℝ}
set_option maxHeartbeats 700000

theorem tilted_error (ht : 0 < t) (hr : 0 < ρ) (hx : Measurable X) (hn : ∀ᵐ z ∂P, 0 ≤ X z)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f m)
    (hl : Measurable (Function.uncurry L)) (hiL : ∀ᵐ x ∂m, Integrable (L x) P)
    (hc : ∀ᵐ x ∂m, (∫ z, |L x z - ρ| ∂P) ≤ √(ρ*(ρ^2*(∫ x, |v x| ∂m)*δ)))
    (hg : (∫ z, X z * exp (-(t*X z)) ∂P) =
      ∫ x, f x * exp (-(t*f x)) * (∫ z, exp (-(t*X z)) * L x z ∂P) ∂m) :
    |(∫ z, X z * exp (-(t*X z)) ∂P) - ρ * (∫ x, f x * exp (-(t*f x)) ∂m) *
      (∫ z, exp (-(t*X z)) ∂P)| ≤ (∫ x, f x ∂m) * √(ρ^3) * √((∫ x, |v x| ∂m)*δ) := by
  let F := fun z => exp (-(t*X z))
  let a := fun x => f x * exp (-(t*f x))
  have hF : Measurable F := (hx.const_mul t).neg.exp
  have hF' : ∀ᵐ z ∂P, |F z| ≤ 1 := by
    filter_upwards [hn] with z hz
    rw [abs_of_pos (show 0 < F z from exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hz))
  have ha : ∀ x, |a x| ≤ f x := by
    intro x
    rw [abs_of_nonneg (show 0 ≤ a x from mul_nonneg (hp _) (exp_pos _).le)]
    exact mul_le_of_le_one_right (hp _) (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (hp _))))
  have ha' : Integrable a m := hi.mono' (hf.mul (hf.const_mul t).neg.exp).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ha x))
  rw [hg]
  refine (integrated_replacement hF hF' hl hiL hc ha').trans ?_
  rw [show ρ*(ρ^2*(∫ x, |v x| ∂m)*δ) = ρ^3*((∫ x, |v x| ∂m)*δ) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ ρ^3),mul_assoc]
  exact mul_le_mul_of_nonneg_right (integral_mono ha'.abs hi ha) (by positivity)

#print axioms tilted_error
end Paper2.Insertion
end
