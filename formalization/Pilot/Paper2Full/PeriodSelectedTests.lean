import Pilot.Paper2Full.PeriodSelectLaw
import Pilot.Paper2Full.PeriodSaturatedLimit

/-! A single subsequence for first and second moments and Laplace transforms, before dilation. -/
open Set MeasureTheory Filter Topology Paper2.Saturation
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 5200000
variable {d : ℕ} [Nonempty (Fin d)] {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  [MeasurableSpace (Orientation (Fin d))] [BorelSpace (Orientation (Fin d))]
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem select_saturated_tests (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ C : Set (Fin d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (T : (Fin d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hi : ∀ r, 0 < r → Integrable (fun z => massAt X hx r z ^ 2) μ)
    (h1 : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (h2 : ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    {ρ : ℝ} (hρ : 0 < ρ) (hmean : ∀ h : (Fin d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => h (y 0)) (X z) ∂μ) = ρ * ∫ y, h y ∂volume) :
    ∃ (ν : Measure (Orientation (Fin d))) (m : ℕ → ℕ) (W : ∀ l, Matrix (Fin d) (Fin d ⊕ Fin (m l)) ℝ),
      IsProbabilityMeasure ν ∧ (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ (Y : ∀ l, ℕ → Ξ l → Set (Fin d → ℝ)) (P : ∀ l, ℕ → ProbabilityMeasure (Ξ l))
        (R : ℕ → ℕ → ℝ),
        (∀ l j z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y l j z ∩ C).Finite) →
        (∀ l, Tendsto (R l) atTop (𝓝 ((m l : ℝ) / |(basis (W l)).det|))) →
        (∀ l j, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Integrable (fun z => observable f (Y l j z)) (P l j : Measure (Ξ l))) →
        (∀ l j, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Integrable (fun z => observable f (Y l j z)) (P l j : Measure (Ξ l))) →
        (∀ l, ∀ i : ℕ → ℕ, StrictMono i →
          ∃ (j : ℕ → ℕ) (B : ProbabilityMeasure Λ) (Z : Λ → Set (Fin d → ℝ)),
            StrictMono j ∧ Measurable (fun z => Measure.count.restrict (Z z)) ∧
            (∀ v : Fin d → ℝ, (B : Measure Λ).map (fun z => (Measure.count.restrict (Z z)).map (v + ·)) =
              (B : Measure Λ).map (fun z => Measure.count.restrict (Z z))) ∧
            (∀ᵐ z ∂(B : Measure Λ), supported (W l) (Z z)) ∧
            intensity (B : Measure Λ) (fun z => Measure.count.restrict (Z z)) = density (W l) ∧
            (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              Tendsto (fun n => ∫ z, observable f (Y l (i (j n)) z) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, observable f (Z z) ∂(B : Measure Λ)))) ∧
            (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              Tendsto (fun n => ∫ z, observable f (Y l (i (j n)) z) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, observable f (Z z) ∂(B : Measure Λ)))) ∧
            (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
              Tendsto (fun n => ∫ z, Real.exp (-observable f (Y l (i (j n)) z)) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, Real.exp (-observable f (Z z)) ∂(B : Measure Λ))))) →
        ∃ j : ℕ → ℕ, (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧
          (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun l => ∫ z, observable f (Y l (j l) z) ∂(P l (j l) : Measure (Ξ l))) atTop
              (𝓝 (∫ x, observable f (orientedSet X x) ∂ν.prod μ))) ∧
          (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun l => ∫ z, observable f (Y l (j l) z) ∂(P l (j l) : Measure (Ξ l))) atTop
              (𝓝 (∫ x, observable f (orientedSet X x) ∂ν.prod μ))) ∧
          (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
            Tendsto (fun l => ∫ z, Real.exp (-observable f (Y l (j l) z)) ∂(P l (j l) : Measure (Ξ l))) atTop
              (𝓝 (∫ x, Real.exp (-observable f (orientedSet X x)) ∂ν.prod μ))) := by
  obtain ⟨ν,m,W,hν,hleft,hw,sel⟩ := haar_select (Ξ := Ξ) X hx T hp hmeas ht hi h1 h2 hρ hmean
  letI : IsProbabilityMeasure ν := hν
  refine ⟨ν,m,W,hν,hleft,hw,?_⟩
  intro Y P R hy hr hi1 hi2 hc
  have hne (l : ℕ) : Nonempty (Fin (m l)) := ⟨⟨0,lt_of_lt_of_le (by decide : 0 < 3) (hw l).1⟩⟩
  have hsel := sel Y (fun l j => (P l j : Measure (Ξ l))) R (fun _ _ => inferInstance)
    hy hr hi1 hi2
  exact hsel
    (fun l f hf sf => by
      letI := hne l
      exact nearRange_saturated (Ω := Λ) (hw l).2.1 hf sf continuous_id
        (fun i hi' => by
          obtain ⟨k,B,Z,hk,hm,hp',hd,he,t,_,_⟩ := hc l i hi'
          exact ⟨k,B,Z,hk,hm,hp',hd,he,t f hf sf⟩))
    (fun l f hf sf => by
      letI := hne l
      exact nearRange_saturated (Ω := Λ) (hw l).2.1 hf sf continuous_id
        (fun i hi' => by
          obtain ⟨k,B,Z,hk,hm,hp',hd,he,_,t,_⟩ := hc l i hi'
          exact ⟨k,B,Z,hk,hm,hp',hd,he,t f hf sf⟩))
    (fun l f hf sf hn => by
      letI := hne l
      exact nearRange_saturated (Ω := Λ) (hw l).2.1 hf sf
        (G := fun a => Real.exp (-a)) (by fun_prop) (fun i hi' => by
          obtain ⟨k,B,Z,hk,hm,hp',hd,he,_,_,t⟩ := hc l i hi'
          exact ⟨k,B,Z,hk,hm,hp',hd,he,t f hf sf hn⟩))

#print axioms select_saturated_tests
end Paper2.Period
