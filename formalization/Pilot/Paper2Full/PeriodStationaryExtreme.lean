import Mathlib.Dynamics.Ergodic.Extreme

/-! Extremality in every class of stationary probability measures containing the law.
This uses invariance of the density under every translation separately.
It does not require a single ergodic translation or a common exceptional set. -/
open Set MeasureTheory Measure Filter Function
open scoped ENNReal
noncomputable section
namespace Paper2.Period
variable {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem stationary_dominated_eq (S : G → Ω → Ω) (hp : ∀ x, MeasurePreserving (S x) P P)
    (he : ∀ A : Set Ω, MeasurableSet A → (∀ x, S x ⁻¹' A =ᵐ[P] A) → P A = 0 ∨ P Aᶜ = 0)
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hq : ∀ x, MeasurePreserving (S x) Q Q)
    (hac : Q ≪ P) : Q = P := by
  have hc : ∃ c, Q.rnDeriv P =ᵐ[P] const Ω c := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro U hU
    let A := Q.rnDeriv P ⁻¹' U
    have hi (x : G) : S x ⁻¹' A =ᵐ[P] A := by
      filter_upwards [(hq x).rnDeriv_comp_aeEq (hp x)] with y hy
      change (Q.rnDeriv P (S x y) ∈ U) = (Q.rnDeriv P y ∈ U)
      exact congrArg (fun t => t ∈ U) hy
    rcases he A (measurable_rnDeriv _ _ hU) hi with ha | ha
    · right
      simpa only [ae_iff,not_not] using ha
    · left
      exact ae_iff.mpr ha
  obtain ⟨c,hc⟩ := hc
  have hsm : Q = c • P := by
    ext A hA
    rw [← setLIntegral_rnDeriv hac]
    exact (lintegral_congr_ae (hc.filter_mono (ae_mono restrict_le_self))).trans (by simp)
  have h1 := congrArg (fun μ : Measure Ω => μ univ) hsm
  simp only [measure_univ,Measure.smul_apply,smul_eq_mul,mul_one] at h1
  rwa [← h1,one_smul] at hsm

theorem stationary_family_extreme (S : G → Ω → Ω) (C : Set (Measure Ω)) (hP : P ∈ C)
    (hs : ∀ μ ∈ C, IsProbabilityMeasure μ ∧ ∀ x, MeasurePreserving (S x) μ μ)
    (he : ∀ A : Set Ω, MeasurableSet A → (∀ x, S x ⁻¹' A =ᵐ[P] A) → P A = 0 ∨ P Aᶜ = 0) :
    P ∈ extremePoints ℝ≥0∞ C := by
  refine mem_extremePoints_iff_left.mpr ⟨hP,?_⟩
  rintro μ hμ ν _ ⟨a,b,ha,_,_,hm⟩
  haveI : IsProbabilityMeasure μ := (hs μ hμ).1
  apply stationary_dominated_eq S (hs P hP).2 he (hs μ hμ).2
  rw [← hm]
  exact (absolutelyContinuous_smul ha.ne').add_right _

#print axioms stationary_dominated_eq
#print axioms stationary_family_extreme
end Paper2.Period
