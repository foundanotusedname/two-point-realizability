import Pilot.Paper3Full.Construction
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Paper 2, th:exact and eq:target. A real probability density and its
reflected convolution. The autocorrelation identities do not need radiality. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped Convolution ContDiff
noncomputable section
namespace Paper2.PairProcess
set_option maxHeartbeats 1000000
variable {d : ℕ} {k : Space d → ℝ}

def targetKernel (k : Space d → ℝ) (x : Space d) : ℝ := ∫ y, k y * k (y-x)

theorem targetKernel_eq (k : Space d → ℝ) :
    targetKernel k = (k ⋆ (fun x => k (-x))) := by
  funext x
  change (∫ y, k y * k (y-x)) = ∫ y, k y * k (-(x-y))
  simp only [neg_sub]

theorem targetKernel_nonneg (hn : ∀ x, 0 ≤ k x) (x : Space d) : 0 ≤ targetKernel k x :=
  integral_nonneg (fun y => mul_nonneg (hn y) (hn (y-x)))

theorem targetKernel_even (k : Space d → ℝ) (x : Space d) : targetKernel k (-x) = targetKernel k x := by
  have ht := integral_add_right_eq_self (μ:=volume) (fun y => k y * k (y-x)) x
  simpa only [targetKernel, sub_neg_eq_add, add_sub_cancel_right, mul_comm] using ht

theorem targetKernel_radial (hr : ∀ x y, ‖x‖ = ‖y‖ → k x = k y)
    (x y : Space d) (hxy : ‖x‖ = ‖y‖) : targetKernel k x = targetKernel k y := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have hex : e x = y := Submodule.reflection_sub hxy
  have hk (z : Space d) : k (e z) = k z := hr _ _ (e.norm_map z)
  have ht := e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z => k z * k (z-e x))
  unfold targetKernel
  rw [← hex]
  simpa only [Function.comp_apply,← map_sub,hk] using ht

theorem reflected_compact (hc : HasCompactSupport k) : HasCompactSupport (fun x => k (-x)) := by
  obtain ⟨K,hK,h⟩ := exists_compact_iff_hasCompactSupport.2 hc
  refine exists_compact_iff_hasCompactSupport.1 ⟨(fun x => -x) '' K,hK.image continuous_neg,?_⟩
  intro x hx
  exact h (-x) (fun ha => hx ⟨-x,ha,neg_neg x⟩)

theorem targetKernel_compact (hc : HasCompactSupport k) : HasCompactSupport (targetKernel k) := by
  rw [targetKernel_eq]
  exact hc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (reflected_compact hc)

theorem targetKernel_smooth (hs : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) :
    ContDiff ℝ ∞ (targetKernel k) := by
  rw [targetKernel_eq]
  exact hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hs
    (hs.continuous.comp continuous_neg).locallyIntegrable

theorem targetKernel_continuous (hs : Continuous k) (hc : HasCompactSupport k) :
    Continuous (targetKernel k) := by
  rw [targetKernel_eq]
  exact (reflected_compact hc).continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hs.locallyIntegrable (hs.comp continuous_neg)

theorem target_reflect_int (hi : Integrable k) : Integrable (fun x => k (-x)) := by
  let e : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  exact (e.measurePreserving.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem targetKernel_integrable (hi : Integrable k) : Integrable (targetKernel k) := by
  rw [targetKernel_eq]
  exact hi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (target_reflect_int hi)

theorem targetKernel_mass (hi : Integrable k) (hm : (∫ x, k x) = 1) :
    (∫ x, targetKernel k x) = 1 := by
  rw [targetKernel_eq,integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi (target_reflect_int hi)]
  change (∫ x, k x) * (∫ x, k (-x)) = 1
  let e : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  have hneg : (∫ x, k (-x)) = ∫ x, k x :=
    e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding k
  rw [hneg,hm,one_mul]

theorem targetKernel_bounded (hs : Continuous k) (hc : HasCompactSupport k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |targetKernel k x| ≤ C := by
  obtain ⟨B,hB⟩ := (targetKernel_compact hc).exists_bound_of_continuous (targetKernel_continuous hs hc)
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x
  exact (Real.norm_eq_abs _).symm.trans_le ((hB x).trans (le_max_left _ _))

theorem targetKernel_sq_pos (hs : Continuous k) (hc : HasCompactSupport k) (hm : (∫ x, k x) = 1) :
    0 < ∫ x, (targetKernel k x)^2 := by
  have hcs : HasCompactSupport (fun x => (targetKernel k x)^2) := by
    obtain ⟨K,hK,h⟩ := exists_compact_iff_hasCompactSupport.2 (targetKernel_compact hc)
    exact exists_compact_iff_hasCompactSupport.1 ⟨K,hK,fun x hx => by simp [h x hx]⟩
  have hi : Integrable (fun x => (targetKernel k x)^2) :=
    ((targetKernel_continuous hs hc).pow 2).integrable_of_hasCompactSupport hcs
  have hn : 0 ≤ (fun x => (targetKernel k x)^2) := fun x => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg (fun x => sq_nonneg _)) ?_
  intro h0
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp h0.symm
  have he : targetKernel k =ᵐ[volume] 0 := by
    filter_upwards [hz] with x hx
    exact sq_eq_zero_iff.mp hx
  have hm' := targetKernel_mass (hs.integrable_of_hasCompactSupport hc) hm
  rw [integral_congr_ae he] at hm'
  simp at hm'

open scoped RealInnerProductSpace ComplexConjugate

/-- Fourier transform with Mathlib's standard real additive character. -/
def targetFT (k : Space d → ℝ) (t : Space d) : ℂ :=
  Real.fourierIntegral (fun x => (k x : ℂ)) t

def targetTwist (k : Space d → ℝ) (t x : Space d) : ℂ :=
  Real.fourierChar (-⟪x,t⟫) • (k x : ℂ)

theorem targetTwist_integrable (hi : Integrable k) (t : Space d) : Integrable (targetTwist k t) :=
  (Real.fourierIntegral_convergent_iff t).mpr hi.ofReal

theorem targetFT_reflect (k : Space d → ℝ) (t : Space d) :
    targetFT (fun x => k (-x)) t = conj (targetFT k t) := by
  let f := fun x => (k x : ℂ)
  change Real.fourierIntegral (fun x => f (-x)) t = conj (Real.fourierIntegral f t)
  rw [← Real.fourierIntegralInv_eq_fourierIntegral_comp_neg,Real.fourierIntegralInv_eq,
    Real.fourierIntegral_eq,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [f,Circle.smul_def,smul_eq_mul,map_mul,Complex.conj_ofReal,
    AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,starRingEnd_self_apply]

theorem targetTwist_convolution (k : Space d → ℝ) (t : Space d) :
    targetTwist (targetKernel k) t = (targetTwist k t ⋆[ContinuousLinearMap.mul ℂ ℂ]
      targetTwist (fun x => k (-x)) t) := by
  funext x
  rw [convolution_mul]
  change (Real.fourierChar (-⟪x,t⟫) : ℂ) * ((∫ y, k y * k (y-x) : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hp : (Real.fourierChar (-⟪x,t⟫) : ℂ) =
      (Real.fourierChar (-⟪y,t⟫) : ℂ) * (Real.fourierChar (-⟪x-y,t⟫) : ℂ) := by
    rw [← Circle.coe_mul,← AddChar.map_add_eq_mul,inner_sub_left]
    rw [show -⟪y,t⟫ + -(⟪x,t⟫ - ⟪y,t⟫) = -⟪x,t⟫ by ring]
  simp only [hp,targetTwist,Circle.smul_def,smul_eq_mul,neg_sub,Complex.ofReal_mul]
  ring

theorem targetKernel_fourier (hi : Integrable k) (t : Space d) :
    targetFT (targetKernel k) t = (‖targetFT k t‖^2 : ℝ) := by
  change (∫ x, targetTwist (targetKernel k) t x) = _
  rw [targetTwist_convolution,integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (targetTwist_integrable hi t) (targetTwist_integrable (target_reflect_int hi) t)]
  change targetFT k t * targetFT (fun x => k (-x)) t = _
  rw [targetFT_reflect,Complex.mul_conj',Complex.ofReal_pow]

theorem targetFT_scale (k : Space d → ℝ) (α : ℝ) (t : Space d) :
    targetFT (fun x => α * k x) t = (α:ℂ) * targetFT k t := by
  unfold targetFT
  rw [Real.fourierIntegral_eq,Real.fourierIntegral_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Circle.smul_def,smul_eq_mul,Complex.ofReal_mul]
  ring

/-- The actual Fourier transform of g₂ − 1 gives eq:target at every frequency. -/
theorem target_spectrum (hi : Integrable k) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (t : Space d) :
    1 + (ρ:ℂ) * targetFT (fun x => (1 + α * targetKernel k x) - 1) t =
      ((1 + ρ * α * ‖targetFT k t‖^2 : ℝ) : ℂ) ∧
    1 ≤ 1 + ρ * α * ‖targetFT k t‖^2 := by
  constructor
  · simp only [add_sub_cancel_left,targetFT_scale,targetKernel_fourier hi,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  · exact le_add_of_nonneg_right (by positivity)

/-- A concrete radial density in every dimension, obtained by applying a
one-dimensional bump to squared distance and normalizing its mass. -/
theorem exists_target_density (d : ℕ) :
    ∃ k : Space d → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ (∀ x, 0 ≤ k x) ∧
      (∫ x, k x) = 1 ∧ ∀ x y, ‖x‖ = ‖y‖ → k x = k y := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let f := fun x : Space d => b (‖x‖ ^ 2)
  have hs : ContDiff ℝ ∞ f := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hn (x : Space d) : 0 ≤ f x := b.nonneg
  have hz (x : Space d) (hx : x ∉ Metric.closedBall (0 : Space d) 2) : f x = 0 := by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    apply b.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (2:ℝ) ≤ ‖x‖ ^ 2
    nlinarith
  have hc : HasCompactSupport f := exists_compact_iff_hasCompactSupport.1
    ⟨_,isCompact_closedBall (0:Space d) 2,hz⟩
  have hi := hs.continuous.integrable_of_hasCompactSupport (μ:=volume) hc
  have hp : 0 < ∫ x, f x := by
    refine (integral_pos_iff_support_of_nonneg hn hi).mpr ?_
    have hp0 : 0 < volume (Metric.ball (0:Space d) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self zero_lt_one⟩
    refine hp0.trans_le (measure_mono ?_)
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    have he : f x = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      change ‖x‖ ^ 2 ≤ (1:ℝ)
      nlinarith [norm_nonneg x]
    exact Function.mem_support.mpr (by rw [he]; exact one_ne_zero)
  refine ⟨fun x => f x / ∫ y, f y,hs.div_const _,?_,fun x => div_nonneg (hn x) hp.le,?_,?_⟩
  · refine exists_compact_iff_hasCompactSupport.1 ⟨_,isCompact_closedBall (0:Space d) 2,?_⟩
    intro x hx
    simp [hz x hx]
  · rw [integral_div,div_self hp.ne']
  · intro x y hxy
    simp only [f,hxy]

#print axioms exists_target_density
#print axioms targetKernel
#print axioms targetKernel_eq
#print axioms targetKernel_nonneg
#print axioms targetKernel_even
#print axioms targetKernel_radial
#print axioms reflected_compact
#print axioms targetKernel_compact
#print axioms targetKernel_smooth
#print axioms targetKernel_continuous
#print axioms target_reflect_int
#print axioms targetKernel_integrable
#print axioms targetKernel_mass
#print axioms targetKernel_bounded
#print axioms targetKernel_sq_pos
#print axioms targetFT
#print axioms targetTwist
#print axioms targetTwist_integrable
#print axioms targetFT_reflect
#print axioms targetTwist_convolution
#print axioms targetKernel_fourier
#print axioms targetFT_scale
#print axioms target_spectrum
end Paper2.PairProcess
end
