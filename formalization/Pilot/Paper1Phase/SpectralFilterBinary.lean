import Pilot.Paper1Phase.SpectralFilterLag
import Pilot.Paper1Phase.SpectralFilterPhase

/-! Inverse filtering for binary stationary observations. The input moments
are specified only on the forward line, at the origin. Neither a filter
nor a cyclic factor is part of the hypotheses. -/
open MeasureTheory Real Set Filter Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Paper1Phase.Spectral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {m : ℕ} {φ : ℝ}

theorem binary_spectral_phase (ht : MeasurePreserving T μ μ) {X : Ω → ℤ}
    (hm : 1 < m) (hφ : 0 < φ) (hφ' : φ < 1) (hX : Measurable X)
    (hb : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1)
    {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t) (hsI : IntegrableOn s (Ioc (-π) π))
    (hc : ∀ k : ℕ, (∫ ω, ((X ω : ℝ) - φ) * ((X (T^[k] ω) : ℝ) - φ) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪(1:ℂ), frequency t ^ k⟫_ℝ) :
    ENNReal.ofReal (φ*(1-φ)/m) ≤ inverseEnergy m s ∧
    (Ergodic (T^[m]) μ → ENNReal.ofReal (φ*(1-φ)/m + ((m:ℝ)-1)*(min φ (1-φ))^2/(m:ℝ)^2)
      ≤ inverseEnergy m s) ∧
    (inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m) →
    (∃ A : Set Ω, MeasurableSet A ∧ ¬ Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n] ⁻¹' A)))
      atTop (nhds (μ.real A * μ.real A))) ∧
    ∃ J : Ω → ℕ, Measurable J ∧
      (∀ j < m, μ.real {ω | J ω = j} = 1 / m) ∧
      (∀ᵐ ω ∂μ, J ω < m ∧ (J (T ω) + 1) % m = J ω) ∧
      ∀ (ι : Type) [Countable ι] (S : ι → Ω → Ω), (∀ a, MeasurePreserving (S a) μ μ) →
        ∀ᵐ ω ∂μ, ∀ a, ∀ n : ℕ, let u := T^[n] (S a ω)
          J u < m ∧ (J (T u) + 1) % m = J u ∧
          (J u = m-1 → ∀ i < m, X (T^[i] u) = X u)) := by
  have hcast : Measurable (fun ω => (X ω : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hX
  have hY : Measurable (fun ω => (X ω : ℝ) - φ) := hcast.sub measurable_const
  have hL := binary_memLp hX hb hφ hφ'
  have hG := lag_gram ht hY (s:=s) hc
  have h := extended_obstruction ht (Nat.zero_lt_of_lt hm) hφ hφ' hL hs hn hsI hG
  exact ⟨h.1,h.2.1,phase_from_spectral_equality ht hm hφ hφ' hL hs hn hsI hG⟩

#print axioms binary_spectral_phase
end Paper1Phase.Spectral
end
