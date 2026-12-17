import Pilot.Paper1Phase.SpectralFilterAngle
import Pilot.Paper1Phase.SpectralFilterModel

/-! The finite-energy branch of the inverse-filter obstruction in the
angular variables of the paper. Covariances are ordinary two-point
moments of the centered input, tested on nonnegative shifts. -/
open MeasureTheory Real Set Filter Function Paper1Phase.InverseFilter
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Paper1Phase.Spectral

theorem spectrum_finite {s : ℝ → ℝ} (hi : IntegrableOn s (Ioc (-π) π)) :
    IsFiniteMeasure (spectrum s) := by
  have h : Integrable (fun t => s t / (2*π)) (volume.restrict (Ioc (-π) π)) := hi.div_const _
  haveI : IsFiniteMeasure (angleMeasure s) := isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral
  unfold spectrum
  infer_instance

theorem angle_inverse_integrable {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t)
    {m : ℕ} (hi : IntegrableOn (fun t => (s t / ‖block m (frequency t)‖^2) / (2 * π)) (Ioc (-π) π)) :
    Integrable (fun z => ‖(block m z)⁻¹‖^2) (spectrum s) := by
  rw [spectrum,integrable_map_measure
    ((block_continuous m).measurable.inv.norm.pow_const 2).aestronglyMeasurable
    frequency_measurable.aemeasurable,angleMeasure,
    integrable_withDensity_iff_integrable_smul' (hs.div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply hi.congr
  exact ae_of_all _ fun t => by
    simp only [comp_apply,smul_eq_mul,norm_inv,inv_pow]
    rw [ENNReal.toReal_ofReal (div_nonneg (hn t) (by positivity : (0:ℝ) ≤ 2*π))]
    simp only [div_eq_mul_inv]
    ring

theorem monomials (ν : Measure ℂ) [IsFiniteMeasure ν] (hz : ∀ᵐ z ∂ν, ‖z‖ = 1) :
    ∃ y : ℕ → Lp ℂ 2 ν, ∀ i, ∀ᵐ z ∂ν, y i z = z^i := by
  have h (i : ℕ) : MemLp (fun z : ℂ => z^i) 2 ν := by
    refine MemLp.of_bound ((continuous_id.pow i).aestronglyMeasurable) 1 ?_
    filter_upwards [hz] with z he
    rw [norm_pow,he,one_pow]
  exact ⟨fun i => (h i).toLp _,fun i => (h i).coeFn_toLp⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {m : ℕ} {φ : ℝ}

theorem spectral_obstruction (ht : MeasurePreserving T μ μ) {X : Ω → ℤ}
    (hm : 0 < m) (hφ : 0 < φ) (hφ' : φ < 1)
    (hX : MemLp (fun ω => (X ω : ℝ) - φ) 2 μ)
    {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t) (hsI : IntegrableOn s (Ioc (-π) π))
    (hc : ∀ i j : ℕ, (∫ ω, ((X (T^[i] ω) : ℝ) - φ) * ((X (T^[j] ω) : ℝ) - φ) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪frequency t ^ i,frequency t ^ j⟫_ℝ)
    (hi : IntegrableOn (fun t => (s t / ‖block m (frequency t)‖^2) / (2 * π)) (Ioc (-π) π)) :
    let I := ∫ t in Ioc (-π) π, (s t / ‖block m (frequency t)‖^2) / (2 * π)
    (∃ G : Ω → ℝ, Model μ T G X m φ ∧ (∫ ω, G ω ^ 2 ∂μ) = I) ∧
      φ*(1-φ)/m ≤ I ∧ (Ergodic (T^[m]) μ →
      φ*(1-φ)/m + ((m:ℝ)-1)*(min φ (1-φ))^2/(m:ℝ)^2 ≤ I) := by
  intro I
  haveI : IsFiniteMeasure (spectrum s) := spectrum_finite hsI
  haveI : NoAtoms (spectrum s) := spectrum_diffuse s
  obtain ⟨y,hy⟩ := monomials _ (spectrum_unit s)
  let Y := hX.toLp _
  have hY : ∀ᵐ ω ∂μ, Y ω = (X ω : ℝ) - φ := hX.coeFn_toLp
  have he (i j : ℕ) : ⟪(koopman ht ^ i) Y,(koopman ht ^ j) Y⟫_ℝ = ⟪y i,y j⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    trans ∫ ω, ((X (T^[i] ω) : ℝ) - φ) * ((X (T^[j] ω) : ℝ) - φ) ∂μ
    · apply integral_congr_ae
      filter_upwards [koopman_ae ht Y i,koopman_ae ht Y j,
        (ht.iterate i).quasiMeasurePreserving.ae hY,
        (ht.iterate j).quasiMeasurePreserving.ae hY] with ω ha hb hi' hj'
      rw [ha,hb,comp_apply,comp_apply,hi',hj']
      simp [RCLike.inner_apply,mul_comm]
    · rw [hc i j,← spectrum_integral hs hn
        (F:=fun z => ⟪z^i,z^j⟫_ℝ) (by fun_prop)]
      apply integral_congr_ae
      filter_upwards [hy i,hy j] with z hi' hj'
      rw [hi',hj']
  obtain ⟨G,hG,hV⟩ := inverse_from_gram ht hm hφ hφ' hY hy (spectrum_unit s) he
    (angle_inverse_integrable hs hn hi)
  have hI : (∫ ω, G ω ^ 2 ∂μ) = I := hV.trans (spectrum_energy hs hn m)
  exact ⟨⟨G,hG,hI⟩,hG.inverse_variance.trans_eq hI,fun h => (hG.ergodic_gap h).trans_eq hI⟩

#print axioms spectrum_finite
#print axioms angle_inverse_integrable
#print axioms monomials
#print axioms spectral_obstruction
end Paper1Phase.Spectral
end
