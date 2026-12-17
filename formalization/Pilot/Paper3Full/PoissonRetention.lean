import Pilot.Paper3Full.PoissonMarkIntegral

/-! Factorial moment measures of the actual thinning, before projecting time. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonPartition Paper3.PoissonExponent Set
open scoped ENNReal Convolution
noncomputable section
namespace Paper3.PoissonMarked
attribute [local instance] PoissonEdges.law_prob
variable {d : ℕ} {p : SpaceTime d → ℝ} {b : EuclideanSpace ℝ (Fin d) → ℝ}

theorem retained_one (hp : Measurable p) (bp : ∀ a, p a ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    {w : SpaceTime d → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ z, sum_one p (escape b) w z ∂sampleLaw (intensity d)) =
    ∫⁻ a, (w a * ENNReal.ofReal (p a)) * ENNReal.ofReal (Real.exp (-(a.2 * ∫ x, b x)))
      ∂intensity d := by
  unfold sampleLaw
  rw [lintegral_prod _ (sum_one_meas hp (escape_meas hm) hw).aemeasurable]
  simp_rw [average_one bp (escape_bounds hb)]
  exact one_exponent hm hi hb (w:=fun a => w a * ENNReal.ofReal (p a)) (hw.mul hp.ennreal_ofReal)

theorem retained_two (hp : Measurable p) (bp : ∀ a, p a ∈ Icc 0 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (he : ∀ z, b (-z) = b z) {w : SpaceTime d → SpaceTime d → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) :
    (∫⁻ z, sum_two p (escape b) w z ∂sampleLaw (intensity d)) =
    ∫⁻ a, ∫⁻ c, ((w a c * ENNReal.ofReal (p a * p c)) * ENNReal.ofReal (1 - b (a.1-c.1))) *
      ENNReal.ofReal (Real.exp (-((a.2+c.2) * (∫ x, b x)) + min a.2 c.2 * (b ⋆ b) (a.1-c.1)))
      ∂intensity d ∂intensity d := by
  unfold sampleLaw
  rw [lintegral_prod _ (sum_two_meas hp (escape_meas hm) hw).aemeasurable]
  simp_rw [average_two bp (escape_bounds hb)]
  exact pair_exponent hm hi hb he (w:=fun a c => w a c * ENNReal.ofReal (p a * p c))
    (hw.mul ((hp.comp measurable_fst).mul (hp.comp measurable_snd)).ennreal_ofReal)

#print axioms retained_one
#print axioms retained_two
end Paper3.PoissonMarked
end
