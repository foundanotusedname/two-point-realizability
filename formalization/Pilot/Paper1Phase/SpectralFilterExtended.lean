import Pilot.Paper1Phase.SpectralFilterDensity

/-! State the variance bound using an extended integral, including spectra
for which the inverse energy is infinite. -/
open MeasureTheory Real Set Filter Function Paper1Phase.InverseFilter
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Paper1Phase.Spectral

def inverseEnergy (m : ℕ) (s : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (-π) π, ENNReal.ofReal ((s t / ‖block m (frequency t)‖^2) / (2 * π))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {m : ℕ} {φ : ℝ}

theorem extended_obstruction (ht : MeasurePreserving T μ μ) {X : Ω → ℤ}
    (hm : 0 < m) (hφ : 0 < φ) (hφ' : φ < 1)
    (hX : MemLp (fun ω => (X ω : ℝ) - φ) 2 μ)
    {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t) (hsI : IntegrableOn s (Ioc (-π) π))
    (hc : ∀ i j : ℕ, (∫ ω, ((X (T^[i] ω) : ℝ) - φ) * ((X (T^[j] ω) : ℝ) - φ) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪frequency t ^ i,frequency t ^ j⟫_ℝ) :
    ENNReal.ofReal (φ*(1-φ)/m) ≤ inverseEnergy m s ∧
    (Ergodic (T^[m]) μ → ENNReal.ofReal (φ*(1-φ)/m + ((m:ℝ)-1)*(min φ (1-φ))^2/(m:ℝ)^2)
      ≤ inverseEnergy m s) ∧
    (inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m) →
      ∃ G : Ω → ℝ, Model μ T G X m φ ∧ (∫ ω, G ω ^ 2 ∂μ) = φ*(1-φ)/m) := by
  by_cases ht' : inverseEnergy m s = ∞
  · refine ⟨ht'.symm ▸ le_top,fun _ => ht'.symm ▸ le_top,fun he => ?_⟩
    exact False.elim (ENNReal.ofReal_ne_top (he.symm.trans ht'))
  let f := fun t => (s t / ‖block m (frequency t)‖^2) / (2 * π)
  let ν := volume.restrict (Ioc (-π) π)
  have hf : Measurable f := (hs.div (((block_continuous m).measurable.comp
    frequency_measurable).norm.pow_const 2)).div_const _
  have h0 : ∀ᵐ t ∂ν, 0 ≤ f t := ae_of_all _ fun t =>
    div_nonneg (div_nonneg (hn t) (sq_nonneg _)) (by positivity)
  have hi : Integrable f ν := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact lt_top_iff_ne_top.mpr ht'
  have hE : ENNReal.ofReal (∫ t, f t ∂ν) = inverseEnergy m s :=
    ofReal_integral_eq_lintegral_ofReal hi h0
  obtain ⟨⟨G,hG,hI⟩,h1,h2⟩ := spectral_obstruction ht hm hφ hφ' hX hs hn hsI hc (m:=m) hi
  refine ⟨(ENNReal.ofReal_le_ofReal h1).trans_eq hE,
    fun he => (ENNReal.ofReal_le_ofReal (h2 he)).trans_eq hE,fun he => ⟨G,hG,hI.trans ?_⟩⟩
  have he' := congrArg ENNReal.toReal (hE.trans he)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae h0),
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hφ.le (sub_nonneg.mpr hφ'.le))
      (Nat.cast_nonneg _))] at he'
  exact he'

#print axioms extended_obstruction
end Paper1Phase.Spectral
end
