import Pilot.Paper2Full.PeriodOrientLimit
import Pilot.Paper2Full.PeriodLawDiagonal

/-!
# From fixed-template control to selection at the Haar target

Only fixed-template estimates are requested of the candidates. No
control of their convergence rates in the period is assumed. One
selected sequence realizes all three limits and the intensity limit.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 5500000
variable {d Ω : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [MeasurableSpace Ω] [MeasurableSpace (Orientation d)] [BorelSpace (Orientation d)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)]

theorem haar_select (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hi : ∀ r, 0 < r → Integrable (fun z => massAt X hx r z ^ 2) μ)
    (h1 : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (h2 : ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    {ρ : ℝ} (hρ : 0 < ρ) (hmean : ∀ h : (d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      (∫ z, observable (fun y : Fin 1 → d → ℝ => h (y 0)) (X z) ∂μ) = ρ * ∫ y, h y ∂volume) :
    ∃ (ν : Measure (Orientation d)) (m : ℕ → ℕ) (W : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
      IsProbabilityMeasure ν ∧ (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ (Y : ∀ l, ℕ → Ξ l → Set (d → ℝ)) (P : ∀ l, ℕ → Measure (Ξ l)) (R : ℕ → ℕ → ℝ),
        (∀ l j, IsProbabilityMeasure (P l j)) →
        (∀ l j z, ∀ C : Set (d → ℝ), IsCompact C → (Y l j z ∩ C).Finite) →
        (∀ l, Tendsto (R l) atTop (𝓝 ((m l : ℝ) / |(basis (W l)).det|))) →
        (∀ l j, ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Integrable (fun z => observable f (Y l j z)) (P l j)) →
        (∀ l j, ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Integrable (fun z => observable f (Y l j z)) (P l j)) →
        (∀ l, ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          nearRange (fun Q => average (rotated f Q) id (W l))
            (fun j => ∫ z, observable f (Y l j z) ∂P l j)) →
        (∀ l, ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          nearRange (fun Q => average (rotated f Q) id (W l))
            (fun j => ∫ z, observable f (Y l j z) ∂P l j)) →
        (∀ l, ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
          nearRange (fun Q => average (rotated f Q) (fun a => Real.exp (-a)) (W l))
            (fun j => ∫ z, Real.exp (-observable f (Y l j z)) ∂P l j)) →
        ∃ j : ℕ → ℕ, (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧
          (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun l => ∫ z, observable f (Y l (j l) z) ∂P l (j l)) atTop
              (𝓝 (∫ x, observable f (orientedSet X x) ∂ν.prod μ))) ∧
          (∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun l => ∫ z, observable f (Y l (j l) z) ∂P l (j l)) atTop
              (𝓝 (∫ x, observable f (orientedSet X x) ∂ν.prod μ))) ∧
          (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
            Tendsto (fun l => ∫ z, Real.exp (-observable f (Y l (j l) z)) ∂P l (j l)) atTop
              (𝓝 (∫ x, Real.exp (-observable f (orientedSet X x)) ∂ν.prod μ))) := by
  obtain ⟨ν,m,W,hν,hleft,hw,hd,t1,t2,tl⟩ := approximate_haar X hx T hp hmeas ht hi h1 h2 hρ hmean
  letI : IsProbabilityMeasure ν := hν
  have hsq (r : ℝ) (_ : 0 < r) := oriented_count_second (ν := ν) X hx hi r
    (oriented_count_measurable X hx h1 r)
  have hy := orientedSet_finite X hx
  refine ⟨ν,m,W,hν,hleft,hw,?_⟩
  intro Y P R hP hY hr hi1 hi2 he1 he2 heL
  refine law_diagonal (μ := ν.prod μ) (orientedSet X) Y P hP hy hY ?_ hi1 ?_ hi2
    (fun l => (m l : ℝ) / |(basis (W l)).det|) R hd hr
    (fun l f Q => average (rotated f Q) id (W l)) t1 he1
    (fun l f Q => average (rotated f Q) id (W l)) t2 he2
    (fun l f Q => average (rotated f Q) (fun a => Real.exp (-a)) (W l)) tl heL
  · intro f hf sf
    exact test_integrable (by decide : 1 ≤ 2) _ hy hsq f hf sf
      (oriented_test_measurable X hx h1 hf sf)
  · intro f hf sf
    exact test_integrable (by decide : 2 ≤ 2) _ hy hsq f hf sf
      (oriented_test_measurable X hx h2 hf sf)

#print axioms haar_select

end Paper2.Period
