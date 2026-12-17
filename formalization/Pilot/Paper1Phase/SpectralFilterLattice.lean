import Pilot.Paper1Phase.SpectralFilterBinary
import Pilot.Paper1Phase.SpectralFilterLines

/-! On a countable lattice, all origins are covered simultaneously. Every
site has a unique offset in its block, including on the negative half of
each line. The action law is needed only for shifts in the direction u. -/
open MeasureTheory Real Set Filter Function
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Paper1Phase.Spectral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Λ : Type} [AddCommGroup Λ] [Countable Λ] {m : ℕ} {φ : ℝ}

theorem lattice_spectral_equality (S : Λ → Ω → Ω) (u : Λ)
    (hS : ∀ a, MeasurePreserving (S a) μ μ) (hact : ∀ a ω, S (a+u) ω = S u (S a ω))
    {X : Ω → ℤ} (hm : 1 < m) (hφ : 0 < φ) (hφ' : φ < 1) (hX : Measurable X)
    (hb : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1)
    {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t) (hsI : IntegrableOn s (Ioc (-π) π))
    (hc : ∀ k : ℕ, (∫ ω, ((X ω : ℝ) - φ) * ((X ((S u)^[k] ω) : ℝ) - φ) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪(1:ℂ), frequency t ^ k⟫_ℝ)
    (he : inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m)) :
    (∃ A : Set Ω, MeasurableSet A ∧ ¬ Tendsto (fun n : ℕ => μ.real (A ∩ ((S u)^[n] ⁻¹' A)))
      atTop (nhds (μ.real A * μ.real A))) ∧
    ∃ J : Ω → ℕ, Measurable J ∧ (∀ j < m, μ.real {ω | J ω = j} = 1 / m) ∧
      (∀ᵐ ω ∂μ, J ω < m ∧ (J (S u ω) + 1) % m = J ω) ∧
      ∀ᵐ ω ∂μ, ∀ a : Λ, ∃! i : ℕ, i < m ∧ J (S (a - i • u) ω) = m-1 ∧
        ∀ k < m, X (S ((a - i • u) + k • u) ω) = X (S a ω) := by
  obtain ⟨hmix,J,hJ,hu,hcy,hall⟩ :=
    (binary_spectral_phase (hS u) hm hφ hφ' hX hb hs hn hsI hc).2.2 he
  refine ⟨hmix,J,hJ,hu,hcy,?_⟩
  filter_upwards [hall Λ S hS] with ω hω
  have hit (b : Λ) (k : ℕ) : S (b + k • u) ω = (S u)^[k] (S b ω) := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,← add_assoc,hact,ih,iterate_succ_apply']
  have hbd (a : Λ) : J (S a ω) < m := (hω a 0).1
  have hstep (a : Λ) : (J (S (a+u) ω) + 1) % m = J (S a ω) := by
    rw [hact]
    exact (hω a 0).2.1
  have hcopy (b : Λ) (hj : J (S b ω) = m-1) (i : ℕ) (hi : i < m) :
      X (S (b+i • u) ω) = X (S b ω) := by
    rw [hit]
    exact (hω b 0).2.2 hj i hi
  exact unique_block_origin (u:=u) (J:=fun a => J (S a ω)) (X:=fun b => X (S b ω)) hbd hstep hcopy

#print axioms lattice_spectral_equality
end Paper1Phase.Spectral
end
