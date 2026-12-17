import Pilot.Paper1Tail.QuartetSpin

/-! Conditional cancellation of independent group signs, then integration
in the law of the random partition. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1300000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}

theorem signedPair_meas (hk : Measurable key) (hm : Measurable sign) (x y : Grid d) :
    Measurable (signedPair key sign x y) :=
  Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply x).comp hk)
    ((measurable_pi_apply y).comp hk))
    (((measurable_pi_apply x).comp hm).mul ((measurable_pi_apply y).comp hm)) measurable_const

theorem signedPair_integrable (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (x y : Grid d) :
    Integrable (signedPair key sign x y) μ := by
  apply (integrable_const (1:ℝ)).mono' (signedPair_meas hk hm x y).aestronglyMeasurable
  filter_upwards with ω
  unfold signedPair
  split <;> rcases hs ω x with hx|hx <;> rcases hs ω y with hy|hy <;> norm_num [hx,hy]

theorem centered_integrable (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (x : Grid d) :
    Integrable (fun z => centered key sign z x) (μ.prod (coins d)) :=
  (integrable_const (1:ℝ)).mono' (centered_meas hk hm x).aestronglyMeasurable
    (ae_of_all _ fun z => centered_bound hs z x)

theorem product_integrable (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (x y : Grid d) :
    Integrable (fun z => centered key sign z x * centered key sign z y) (μ.prod (coins d)) := by
  apply (integrable_const (1:ℝ)).mono'
    ((centered_meas hk hm x).mul (centered_meas hk hm y)).aestronglyMeasurable
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_one₀ (centered_bound hs z x) (norm_nonneg _) (centered_bound hs z y)

theorem centered_mean (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (x : Grid d) :
    (∫ z, centered key sign z x ∂μ.prod (coins d)) = 0 := by
  rw [integral_prod _ (centered_integrable μ hk hm hs x)]
  simp only [centered,div_eq_mul_inv,integral_mul_const,integral_const_mul,spin_mean,mul_zero,
    zero_mul,integral_zero]

theorem mean (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (x : Grid d) :
    (∫ z, output key sign z x ∂μ.prod (coins d)) = 1/2 := by
  unfold output
  rw [integral_add (integrable_const _) (centered_integrable μ hk hm hs x),centered_mean μ hk hm hs]
  simp [Measure.real]

omit [MeasurableSpace Ω] in
theorem conditional_product (key : Ω → Grid d → Grid d) (sign : Ω → Grid d → ℝ)
    (x y : Grid d) (ω : Ω) :
    (∫ w, centered key sign (ω,w) x * centered key sign (ω,w) y ∂coins d) =
      signedPair key sign x y ω / 4 := by
  have he (w : Coins d) : centered key sign (ω,w) x * centered key sign (ω,w) y =
      (sign ω x * sign ω y / 4) * (spin (w (key ω x)) * spin (w (key ω y))) := by
    unfold centered
    ring
  simp only [he,integral_const_mul,spin_product,signedPair]
  split <;> ring

theorem centered_covariance (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (x y : Grid d) :
    (∫ z, centered key sign z x * centered key sign z y ∂μ.prod (coins d)) =
      (∫ ω, signedPair key sign x y ω ∂μ) / 4 := by
  rw [integral_prod _ (product_integrable μ hk hm hs x y)]
  simp only [conditional_product,div_eq_mul_inv,integral_mul_const]

theorem covariance (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (x y : Grid d) :
    (∫ z, output key sign z x * output key sign z y ∂μ.prod (coins d)) - (1/2:ℝ)^2 =
      (∫ ω, signedPair key sign x y ω ∂μ) / 4 := by
  have he (z : Ω × Coins d) : output key sign z x * output key sign z y =
      (1/2:ℝ)^2 + (1/2:ℝ) * (centered key sign z x + centered key sign z y) +
        centered key sign z x * centered key sign z y := by unfold output; ring
  have ix := centered_integrable μ hk hm hs x
  have iy := centered_integrable μ hk hm hs y
  have il : Integrable (fun z => 1/2 * (centered key sign z x + centered key sign z y))
      (μ.prod (coins d)) := (ix.add iy).const_mul (1/2:ℝ)
  have ia : Integrable (fun z => (1/2:ℝ)^2 + 1/2 * (centered key sign z x + centered key sign z y))
      (μ.prod (coins d)) := (integrable_const _).add il
  simp only [he]
  rw [integral_add ia (product_integrable μ hk hm hs x y),
    integral_add (integrable_const _) il,integral_const_mul,integral_add ix iy,
    centered_mean μ hk hm hs,centered_mean μ hk hm hs,centered_covariance μ hk hm hs]
  simp [Measure.real]

#print axioms signedPair_meas
#print axioms signedPair_integrable
#print axioms centered_integrable
#print axioms product_integrable
#print axioms centered_mean
#print axioms mean
#print axioms conditional_product
#print axioms centered_covariance
#print axioms covariance
end Paper1Tail.QuartetSpin
end
