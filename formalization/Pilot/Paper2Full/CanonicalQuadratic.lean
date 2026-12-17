import Pilot.Paper2Full.TestProduct
import Pilot.Paper2Full.TargetKernel

/-! The convolution part of the variance is controlled by one power of
mass when the spatial test is bounded by one. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1250000
variable {d : ℕ} {ρ α : ℝ} {k : Space d → ℝ} {f : Space d → ℝ≥0∞}

theorem kernel_unit (hi : Integrable k) (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (x : Space d) : (∫⁻ y, ENNReal.ofReal (targetKernel k (x-y))) = 1 := by
  rw [lintegral_sub_left_eq_self (fun u => ENNReal.ofReal (targetKernel k u)),
    ← ofReal_integral_eq_lintegral_ofReal (targetKernel_integrable hi)
      (ae_of_all _ (targetKernel_nonneg hn)),targetKernel_mass hi hk,ENNReal.ofReal_one]

theorem quadratic_upper (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1) (hf : Measurable f) (hb : ∀ u, f u ≤ 1)
    (ρ : ℝ) :
    quadratic ρ (fun u => 1+α*targetKernel k u) f ≤
      (∫⁻ x, f x)*(∫⁻ x, f x)*ENNReal.ofReal (ρ^2) + (∫⁻ x, f x)*ENNReal.ofReal (ρ^2*α) := by
  have hi : Integrable k volume := hs.integrable_of_hasCompactSupport hc
  have hm := (targetKernel_continuous hs hc).measurable.ennreal_ofReal
  let B := ENNReal.ofReal (ρ^2*α)
  let A := ENNReal.ofReal (ρ^2)
  let M := ∫⁻ x, f x
  have he : M*M*A + M*B = ∫⁻ x, (f x*M)*A + f x*B := by
    rw [lintegral_add_left ((hf.mul measurable_const).mul measurable_const),
      lintegral_mul_const _ (hf.mul measurable_const),lintegral_mul_const _ hf,lintegral_mul_const _ hf]
  change _ ≤ M*M*A + M*B
  rw [he]
  apply lintegral_mono
  intro x
  let w := fun y => ENNReal.ofReal (targetKernel k (x-y))
  have hw : Measurable w := hm.comp (measurable_const.sub measurable_id)
  have hw1 : (∫⁻ y, w y) = 1 := kernel_unit hi hn hk x
  calc
    _ ≤ ∫⁻ y, f x*f y*A + f x*B*w y := by
      apply lintegral_mono
      intro y
      have hp := targetKernel_nonneg hn (x-y)
      have hρ := sq_nonneg ρ
      dsimp only
      rw [mul_add,mul_one,← mul_assoc (ρ^2) α,
        ENNReal.ofReal_add hρ (mul_nonneg (mul_nonneg hρ ha) hp),
        ENNReal.ofReal_mul (mul_nonneg hρ ha),mul_add]
      apply add_le_add le_rfl
      change f x*f y*(B*w y) ≤ _
      rw [mul_assoc (f x) B]
      exact mul_le_mul_right' ((mul_le_mul_left' (hb y) (f x)).trans_eq (mul_one _)) _
    _ = _ := by
      rw [lintegral_add_left ((measurable_const.mul hf).mul measurable_const),
        lintegral_mul_const _ (measurable_const.mul hf),lintegral_const_mul _ hf,
        lintegral_const_mul _ hw,hw1,mul_one]

#print axioms kernel_unit
#print axioms quadratic_upper
end Paper2.Canonical
end
