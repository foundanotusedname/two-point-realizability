import Pilot.Paper2Full.PeriodSelectedTests
import Pilot.Paper2Full.PeriodNormalizedLaw

/-! Normalize selected laws after identifying their stationary cluster limits. -/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Saturation
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 6800000
variable {d : ℕ} [Nonempty (Fin d)] {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  [MeasurableSpace (Orientation (Fin d))] [BorelSpace (Orientation (Fin d))]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem normalized_haar_selection (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ C : Set (Fin d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (T : (Fin d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hm : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hi : ∀ r, 0 < r → Integrable (fun z => massAt X hx r z ^ 2) μ)
    (h1 : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (h2 : ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    {ρ : ℝ} (hρ : 0 < ρ) (hmean : ∀ h : (Fin d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => h (y 0)) (X z) ∂μ) = ρ * ∫ y, h y ∂volume) :
    ∃ (ν : Measure (Orientation (Fin d))) (m : ℕ → ℕ) (W : ∀ l, Matrix (Fin d) (Fin d ⊕ Fin (m l)) ℝ)
      (hν : IsProbabilityMeasure ν), (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ (Y : ∀ l, ℕ → Ξ l → Set (Fin d → ℝ)) (P : ∀ l, ℕ → ProbabilityMeasure (Ξ l))
        (R : ℕ → ℕ → ℝ)
        (hy : ∀ l j z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y l j z ∩ C).Finite)
        (hY : ∀ l j, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Measurable (fun z => observable f (Y l j z))),
        (∀ l, Tendsto (R l) atTop (𝓝 ((m l : ℝ) / |(basis (W l)).det|))) →
        (∀ l j, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
          (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y l j z)
            ∂(P l j : Measure (Ξ l))) = R l j * ∫ y, g y ∂volume) →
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
        ∃ (j : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (N : ℕ),
          (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧ Tendsto a atTop (𝓝 1) ∧
          (∀ n : ℕ, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
            (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0))
              (dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z)) ∂(P (n+N) (j (n+N)) : Measure (Ξ (n+N)))) =
              ρ * ∫ y, g y ∂volume) ∧
          Tendsto (fun n => (P (n+N) (j (n+N))).map (measurable_coordinate_config
            (fun z => dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z))
            (fun z => dilated_finite (ha (n+N)).ne' _ (hy (n+N) (j (n+N)) z))
            (dilated_measurable (ha (n+N)).ne' _ (hY (n+N) (j (n+N))))).aemeasurable) atTop
            (𝓝 (ProbabilityMeasure.map (⟨ν.prod μ,by letI := hν; infer_instance⟩ : ProbabilityMeasure (Orientation (Fin d) × Ω))
              (measurable_coordinate_config (orientedSet X) (orientedSet_finite X hx)
                (fun _ h s => oriented_test_measurable X hx h1 h s)).aemeasurable)) ∧
          (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun n => ∫ z, observable f (dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z))
              ∂(P (n+N) (j (n+N)) : Measure (Ξ (n+N)))) atTop
              (𝓝 (∫ z, observable f (orientedSet X z) ∂ν.prod μ))) ∧
          (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun n => ∫ z, observable f (dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z))
              ∂(P (n+N) (j (n+N)) : Measure (Ξ (n+N)))) atTop
              (𝓝 (∫ z, observable f (orientedSet X z) ∂ν.prod μ))) := by
  obtain ⟨ν,m,W,hν,hleft,hw,sel⟩ := select_saturated_tests (Ξ := Ξ) (Λ := Λ) X hx T hp hm ht hi h1 h2 hρ hmean
  letI : IsProbabilityMeasure ν := hν
  refine ⟨ν,m,W,hν,hleft,hw,?_⟩
  intro Y P R hy hY hr hYμ hi1 hi2 hc
  obtain ⟨j,hj,hR,tm1,tm2,tl⟩ := sel Y P R hy hr hi1 hi2 hc
  obtain ⟨a,ha,N,hta,he,tw,t1,t2⟩ := normalized_laws
    (⟨ν.prod μ,inferInstance⟩ : ProbabilityMeasure (Orientation (Fin d) × Ω)) (fun n => P n (j n))
    (orientedSet X) (fun n => Y n (j n)) (orientedSet_finite X hx) (fun n => hy n (j n))
    (fun _ h s => oriented_test_measurable X hx h1 h s) (fun n => hY n (j n))
    (fun n => hi1 n (j n)) tm1 (fun n => hi2 n (j n)) tm2 tl hρ hR (fun n => hYμ n (j n))
  exact ⟨j,a,ha,N,hj,hR,hta,he,tw,t1,t2⟩

#print axioms normalized_haar_selection

end Paper2.Period
