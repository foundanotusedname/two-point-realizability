import Pilot.Paper1Phase.RankPhaseFejer
import Pilot.Paper1Phase.SpectralFilterExtended

/-! Cancel the block multiplier only off its null set of roots. The inverse
energy here is the extended Lebesgue integral used by the phase theorem. -/
open MeasureTheory Real Set Paper1Phase.Spectral
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 950000
variable {m n l : ℕ} {K v : ℝ}

theorem geom_ae_nonzero (hm : 0 < m) :
    ∀ᵐ t ∂volume.restrict (Ioc (-π) π), Paper1Phase.Spectral.block m (frequency t) ≠ 0 := by
  let ν := (volume.restrict (Ioc (-π) π)).map frequency
  haveI : NoAtoms ν := by
    constructor
    intro z
    unfold ν
    rw [Measure.map_apply frequency_measurable (measurableSet_singleton z),
      Measure.restrict_apply (frequency_measurable (measurableSet_singleton z))]
    apply Set.Subsingleton.measure_zero
    intro a ha b hb
    have h : (Circle.exp a : ℂ) = (Circle.exp b : ℂ) :=
      (show frequency a = z from ha.1).trans (show frequency b = z from hb.1).symm
    exact (Circle.arg_exp ha.2.1 ha.2.2).symm.trans
      ((congrArg Complex.arg h).trans (Circle.arg_exp hb.2.1 hb.2.2))
  have h : ∀ᵐ z ∂ν, Paper1Phase.Spectral.block m z ≠ 0 :=
    (roots_null ν hm).mono fun _ hz => block_nonzero hz
  exact (ae_map_iff frequency_measurable.aemeasurable
    (measurableSet_eq_fun (block_continuous m).measurable measurable_const).compl).mp h

theorem inverse_multiplier (hm : 0 < m) {g s : ℝ → ℝ} (hc : Continuous g)
    (hg : ∀ t, 0 ≤ g t) (he : ∀ t, s t = fejer m t * g t) :
    inverseEnergy m s = ENNReal.ofReal (angular g / m) := by
  let ν := volume.restrict (Ioc (-π) π)
  let f := fun t => (g t / m) / (2*π)
  have hi : Integrable f ν :=
    ((hc.div_const (m:ℝ)).div_const (2*π)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : ∀ᵐ t ∂ν, 0 ≤ f t := ae_of_all _ fun t =>
    div_nonneg (div_nonneg (hg t) (Nat.cast_nonneg _)) (by positivity)
  have hI : (∫ t, f t ∂ν) = angular g / m := by
    unfold f angular ν
    rw [integral_div,integral_div,div_right_comm]
  rw [← hI,ofReal_integral_eq_lintegral_ofReal hi hn,inverseEnergy]
  apply lintegral_congr_ae
  filter_upwards [geom_ae_nonzero hm] with t ht
  rw [he,fejer]
  have hz := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
  have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold f
  congr 1
  field_simp
  ring

/-- Marginal spectral density on the axis for the blocked endpoint. -/
def lineDensity (m n : ℕ) (K v t : ℝ) := v/(K-1) * (K * fejer m t - fejer n t)

theorem line_continuous (m n : ℕ) (K v : ℝ) : Continuous (lineDensity m n K v) :=
  continuous_const.mul ((continuous_const.mul (fejer_continuous m)).sub (fejer_continuous n))

theorem line_energy (hm : 0 < m) (hl : 0 < l) (hK : 1 < K) (hL : (l:ℝ) ≤ K) (hv : 0 < v) :
    (∀ t, 0 ≤ lineDensity m (m*l) K v t) ∧
    inverseEnergy m (lineDensity m (m*l) K v) = ENNReal.ofReal (v/m) := by
  let g := fun t : ℝ => v/(K-1) * (K - fejer l (m*t))
  have hg (t : ℝ) : 0 ≤ g t := mul_nonneg (div_nonneg hv.le (sub_nonneg.mpr hK.le))
    (sub_nonneg.mpr ((fejer_le l _).trans hL))
  have hc : Continuous (fun t : ℝ => fejer l (m*t)) :=
    (fejer_continuous l).comp (continuous_const.mul continuous_id')
  have hs : Continuous g := continuous_const.mul (continuous_const.sub hc)
  have he (t) : lineDensity m (m*l) K v t = fejer m t * g t := by
    rw [lineDensity,fejer_product]
    unfold g
    ring
  refine ⟨fun t => by rw [he]; exact mul_nonneg (fejer_nonneg m t) (hg t),?_⟩
  rw [inverse_multiplier hm hs hg he]
  unfold g
  rw [angular_mul,angular_sub continuous_const hc,angular_const,fejer_scaled_mean hm hl,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hK.ne')]

theorem line_coefficient (hm : 0 < m) (hn : 0 < n) (K v : ℝ) (k : ℕ) :
    (∫ t in Ioc (-π) π, lineDensity m n K v t / (2 * π) * ⟪(1:ℂ), frequency t ^ k⟫_ℝ) =
      v * (K * Paper1.Closure.sideWeight m k - Paper1.Closure.sideWeight n k) / (K-1) := by
  rw [angular_lag]
  have he : (fun t => lineDensity m n K v t * wave k t) =
      (fun t => v/(K-1)*(K*(fejer m t * wave k t) - fejer n t * wave k t)) := by
    funext t; unfold lineDensity; ring
  rw [he,angular_mul,angular_sub (continuous_const.mul ((fejer_continuous m).mul (wave_continuous _)))
      ((fejer_continuous n).mul (wave_continuous _)),angular_mul,fejer_coefficient hm,fejer_coefficient hn]
  ring

#print axioms geom_ae_nonzero
#print axioms inverse_multiplier
#print axioms line_continuous
#print axioms line_energy
#print axioms line_coefficient
end Paper1.RankPhase
end
