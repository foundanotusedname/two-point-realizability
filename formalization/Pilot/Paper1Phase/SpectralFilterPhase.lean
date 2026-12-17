import Pilot.Paper1Phase.SpectralFilterExtended

/-! The equality conclusion directly in terms of the angular spectral
integral, for any countable family of starting points of the lines. -/
open MeasureTheory Real Set Filter Function Paper1Phase.InverseFilter
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Paper1Phase.Spectral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {m : ℕ} {φ : ℝ}

theorem phase_from_spectral_equality (ht : MeasurePreserving T μ μ) {X : Ω → ℤ}
    (hm : 1 < m) (hφ : 0 < φ) (hφ' : φ < 1)
    (hX : MemLp (fun ω => (X ω : ℝ) - φ) 2 μ)
    {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t) (hsI : IntegrableOn s (Ioc (-π) π))
    (hc : ∀ i j : ℕ, (∫ ω, ((X (T^[i] ω) : ℝ) - φ) * ((X (T^[j] ω) : ℝ) - φ) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪frequency t ^ i,frequency t ^ j⟫_ℝ)
    (he : inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m)) :
    (∃ A : Set Ω, MeasurableSet A ∧ ¬ Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n] ⁻¹' A)))
      atTop (nhds (μ.real A * μ.real A))) ∧
    ∃ J : Ω → ℕ, Measurable J ∧
      (∀ j < m, μ.real {ω | J ω = j} = 1 / m) ∧
      (∀ᵐ ω ∂μ, J ω < m ∧ (J (T ω) + 1) % m = J ω) ∧
      ∀ (ι : Type) [Countable ι] (S : ι → Ω → Ω), (∀ a, MeasurePreserving (S a) μ μ) →
        ∀ᵐ ω ∂μ, ∀ a, ∀ n : ℕ, let u := T^[n] (S a ω)
          J u < m ∧ (J (T u) + 1) % m = J u ∧
          (J u = m-1 → ∀ i < m, X (T^[i] u) = X u) := by
  obtain ⟨G,hG,hI⟩ := (extended_obstruction ht (Nat.zero_lt_of_lt hm) hφ hφ' hX hs hn hsI hc).2.2 he
  refine ⟨hG.not_mixing hI hm,phase T G m,hG.phase_meas,hG.phase_uniform hI,hG.phase_cycle hI,?_⟩
  intro ι _ S hS
  filter_upwards [hG.all_chains S hS hI] with ω hω
  intro a n
  exact ⟨(hω a n).1,(hω a n).2.1,(hω a n).2.2.2⟩

#print axioms phase_from_spectral_equality
end Paper1Phase.Spectral
end
