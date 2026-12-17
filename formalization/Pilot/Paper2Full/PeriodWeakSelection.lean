import Pilot.Paper2Full.PeriodClusterTests
import Pilot.Paper2Full.PeriodGibbsSelection

/-!
# Diagonal Gibbs selection from fixed-template weak limits

The input to the subsequence argument consists of weak limits of the raw
counting measure laws on each fixed template, their distance support and
the asymptotic lower bound on intensity. The packing inequality and
compact fourth moments give intensity convergence along every subsequence
and convergence of the three families of test expectations.
-/

open scoped ENNReal ContDiff
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Saturation
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 9400000
variable {d : ℕ} [Nonempty (Fin d)] {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  [MeasurableSpace (Orientation (Fin d))] [BorelSpace (Orientation (Fin d))]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weak_gibbs_selection (X : Ω → Set (Fin d → ℝ))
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
    ∃ (ν : Measure (Orientation (Fin d))) (m : ℕ → ℕ) (W : ∀ l, Matrix (Fin d) (Fin d ⊕ Fin (m l)) ℝ)
      (hν : IsProbabilityMeasure ν), (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ (Y : ∀ l, ℕ → Ξ l → Set (Fin d → ℝ)) (P : ∀ l, ℕ → ProbabilityMeasure (Ξ l))
        (R : ℕ → ℕ → ℝ)
        (hy : ∀ l j z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y l j z ∩ C).Finite)
        (hm : ∀ l k, Measurable (fun z => (coordinateConfig (Y l k z) (hy l k z)).val))
        (U : ∀ l, ℕ → (Fin d → ℝ) → Ξ l → Ξ l)
        (z : ℕ → ℕ → ℝ≥0∞) (v : ℕ → ℕ → Space d → ℝ) (M : ℕ → ℕ → ℝ),
        (∀ l k, Measurable (U l k).uncurry) →
        (∀ l k x, MeasurePreserving (U l k x) (P l k : Measure (Ξ l)) (P l k : Measure (Ξ l))) →
        (∀ l k x uSample y, y ∈ Y l k (U l k x uSample) ↔ x + y ∈ Y l k uSample) →
        (∀ l k, ∀ A : Set (Ξ l), MeasurableSet A →
          (∀ x, U l k x ⁻¹' A =ᵐ[(P l k : Measure (Ξ l))] A) →
          (P l k : Measure (Ξ l)) A = 0 ∨ (P l k : Measure (Ξ l)) Aᶜ = 0) →
        (∀ l k, 0 < z l k) → (∀ l k, z l k ≠ ∞) →
        (∀ l k, ContDiff ℝ ∞ (v l k)) → (∀ l k, HasCompactSupport (v l k)) →
        (∀ l k x, v l k x ∈ Icc 0 (M l k)) → (∀ l k x y, ‖x‖ = ‖y‖ → v l k x = v l k y) →
        (∀ l k, ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
          Resamples (P l k : Measure (Ξ l)) (fun uSample => (coordinateConfig (Y l k uSample) (hy l k uSample)).val)
            t (volume.restrict t) (z l k)
            (field (fun x y => ENNReal.ofReal (v l k (x-y))) (fun _ _ => 0))
            (interaction (fun x y => ENNReal.ofReal (v l k (x-y))) (fun _ _ => 0))) →
        (∀ l, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, density (W l) - ε ≤ R l k) →
        (∀ l j, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
          (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y l j z)
            ∂(P l j : Measure (Ξ l))) = R l j * ∫ y, g y ∂volume) →
        (∀ l, ∀ C : Set (Space d), IsCompact C → ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ k,
          (∫⁻ ξ, (ξ C)^4 ∂(P l k : Measure (Ξ l)).map
            (fun z => (coordinateConfig (Y l k z) (hy l k z)).val)) ≤ B) →
        (∀ l, ∀ i : ℕ → ℕ, StrictMono i →
          ∃ (j : ℕ → ℕ) (B : ProbabilityMeasure Λ) (Z : Λ → Set (Fin d → ℝ)),
            StrictMono j ∧ (∀ᵐ z ∂(B : Measure Λ), supported (W l) (Z z)) ∧
            ∃ hZ : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Z z ∩ K).Finite,
              Measurable (fun z => (coordinateConfig (Z z) (hZ z)).val) ∧
              ∀ F : Measure (Space d) → ℝ, Measurable F →
                Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ c, ∀ ξ, |F ξ| ≤ c) →
                Tendsto (fun n => ∫ ξ, F ξ ∂(P l (i (j n)) : Measure (Ξ l)).map
                  (fun z => (coordinateConfig (Y l (i (j n)) z) (hy l (i (j n)) z)).val)) atTop
                  (𝓝 (∫ ξ, F ξ ∂(B : Measure Λ).map
                    (fun z => (coordinateConfig (Z z) (hZ z)).val)))) →
        ∃ (j : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (N : ℕ),
          (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧ Tendsto a atTop (𝓝 1) ∧
          (∀ n : ℕ, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
            (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0))
              (dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z)) ∂(P (n+N) (j (n+N)) : Measure (Ξ (n+N)))) =
              ρ * ∫ y, g y ∂volume) ∧
          Tendsto (fun n => (P (n+N) (j (n+N))).map (measurable_coordinate_config
            (fun z => dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) z))
            (fun z => dilated_finite (ha (n+N)).ne' _ (hy (n+N) (j (n+N)) z))
            (dilated_measurable (ha (n+N)).ne' _ (measurable_from_counts (Y (n+N) (j (n+N))) (hy (n+N) (j (n+N))) (hm (n+N) (j (n+N)))).1)).aemeasurable) atTop
            (𝓝 (ProbabilityMeasure.map (⟨ν.prod μ,by letI := hν; infer_instance⟩ : ProbabilityMeasure (Orientation (Fin d) × Ω))
              (measurable_coordinate_config (orientedSet X) (orientedSet_finite X hx)
                (fun _ h s => oriented_test_measurable X hx h1 h s)).aemeasurable)) ∧
          (∃ (α : Measure (Fin 2 → Fin d → ℝ)) (β : ℕ → Measure (Fin 2 → Fin d → ℝ)),
            IsLocallyFiniteMeasure α ∧ (∀ n, IsLocallyFiniteMeasure (β n)) ∧
            (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              (∫ y, f y ∂α) = ∫ uSample, observable f (orientedSet X uSample) ∂ν.prod μ) ∧
            (∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              (∫ y, f y ∂β n) = ∫ uSample, observable f (dilatedSet (a (n+N)) (Y (n+N) (j (n+N)) uSample))
                ∂(P (n+N) (j (n+N)) : Measure (Ξ (n+N)))) ∧
            Tendsto (fun n => momentCoordinates (β n)) atTop (𝓝 (momentCoordinates α))) ∧
          ∀ n : ℕ,
            let i := n+N
            let S := fun x => U i (j i) ((a i)⁻¹ • x)
            let D := fun uSample => dilatedSet (a i) (Y i (j i) uSample)
            Measurable S.uncurry ∧
            (∀ x, MeasurePreserving (S x) (P i (j i) : Measure (Ξ i)) (P i (j i) : Measure (Ξ i))) ∧
            (∀ x uSample y, y ∈ D (S x uSample) ↔ x + y ∈ D uSample) ∧
            (∀ A : Set (Ξ i), MeasurableSet A → (∀ x, S x ⁻¹' A =ᵐ[(P i (j i) : Measure (Ξ i))] A) →
              (P i (j i) : Measure (Ξ i)) A = 0 ∨ (P i (j i) : Measure (Ξ i)) Aᶜ = 0) ∧
            ∃ (z' : ℝ≥0∞) (w : Space d → ℝ), z' = z i (j i) * ENNReal.ofReal ((a i ^ d)⁻¹) ∧
              0 < z' ∧ z' ≠ ∞ ∧ (∀ x, w x = v i (j i) ((a i)⁻¹ • x)) ∧ ContDiff ℝ ∞ w ∧
              HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 (M i (j i))) ∧ (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧
              ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
                Resamples (P i (j i) : Measure (Ξ i)) (fun uSample => (coordinateConfig (D uSample)
                  (dilated_finite (ha i).ne' _ (hy i (j i) uSample))).val) t (volume.restrict t) z'
                  (field (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0))
                  (interaction (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0)) := by
  obtain ⟨ν,m,W,hν,hleft,hw,sel⟩ := gibbs_haar_selection (Ξ := Ξ) (Λ := Λ)
    X hx T hp hmeas ht hi h1 h2 hρ hmean
  refine ⟨ν,m,W,hν,hleft,hw,?_⟩
  intro Y P R hy hm U z v M hUm hUp hU hE hz hzf hv hvc hvb hvr hD hlo hmeanY h4 hc
  have hY (l k : ℕ) := (measurable_from_counts (Y l k) (hy l k) (hm l k)).1
  have hI (l : ℕ) := integrable_from_counts (Ξ := fun _ => Ξ l) (fun k => (P l k : Measure (Ξ l)))
    (Y l) (hy l) (hm l) (h4 l)
  have hi1 (l k : ℕ) := (hI l k).1
  have hi2 (l k : ℕ) := (hI l k).2
  obtain ⟨hr,hcluster⟩ := cluster_limits_from_counts (Ξ := Ξ) (Λ := Λ) hw
    Y P R hy U hm hUp hU hlo hmeanY h4 hc
  refine sel Y P R hy hY U z v M hUm hUp hU hE hz hzf hv hvc hvb hvr hD hr hmeanY hi1 hi2 ?_
  intro l i hi'
  obtain ⟨j,B,Z,hj,_,hrest⟩ := hcluster l i hi'
  exact ⟨j,B,Z,hj,hrest⟩

#print axioms weak_gibbs_selection
end Paper2.Period
