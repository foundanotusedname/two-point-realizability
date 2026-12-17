import Pilot.Paper2Full.PeriodNormalizedLaw
import Pilot.Paper2Full.PeriodScaleConfig
import Pilot.Paper2Full.PeriodScaledVague

/-!
# Joint normalization of a sequence of ergodic Gibbs candidates

The same dilations and the same retained indices give exact intensity,
weak convergence, vague convergence of the second factorial measures,
translation ergodicity and the grand canonical equation on every window.
The input laws must already satisfy the unscaled specification.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal ContDiff
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 6500000
variable {d : ℕ} [Nonempty (Fin d)] {Ω : Type} [MeasurableSpace Ω]
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem normalized_gibbs_laws (P : ProbabilityMeasure Ω) (Q : ∀ n, ProbabilityMeasure (Ξ n))
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ C : Set (Fin d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (hy : ∀ n z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y n z ∩ C).Finite)
    (hX : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (hY : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (Y n z)))
    (hi1 : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (Q n : Measure (Ξ n)))
    (hm1 : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, observable f (X z) ∂(P : Measure Ω))))
    (hi2 : ∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (Q n : Measure (Ξ n)))
    (hm2 : ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, observable f (X z) ∂(P : Measure Ω))))
    (hl : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ z, Real.exp (-observable f (Y n z)) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, Real.exp (-observable f (X z)) ∂(P : Measure Ω))))
    (hx2 : ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (X z)) (P : Measure Ω))
    (T : ∀ n, (Fin d → ℝ) → Ξ n → Ξ n)
    (hTm : ∀ n, Measurable (T n).uncurry)
    (hTp : ∀ n v, MeasurePreserving (T n v) (Q n : Measure (Ξ n)) (Q n : Measure (Ξ n)))
    (hT : ∀ n v z y, y ∈ Y n (T n v z) ↔ v + y ∈ Y n z)
    (hE : ∀ n, ∀ A : Set (Ξ n), MeasurableSet A →
      (∀ v, T n v ⁻¹' A =ᵐ[(Q n : Measure (Ξ n))] A) →
      (Q n : Measure (Ξ n)) A = 0 ∨ (Q n : Measure (Ξ n)) Aᶜ = 0)
    (z : ℕ → ℝ≥0∞) (hz : ∀ n, 0 < z n) (hzf : ∀ n, z n ≠ ∞)
    (v : ℕ → Space d → ℝ) (M : ℕ → ℝ) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hvc : ∀ n, HasCompactSupport (v n)) (hvb : ∀ n x, v n x ∈ Icc 0 (M n))
    (hvr : ∀ n x y, ‖x‖ = ‖y‖ → v n x = v n y)
    (hD : ∀ n, ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
      Resamples (Q n : Measure (Ξ n)) (fun uSample => (coordinateConfig (Y n uSample) (hy n uSample)).val)
        t (volume.restrict t) (z n)
        (field (fun x y => ENNReal.ofReal (v n (x-y))) (fun _ _ => 0))
        (interaction (fun x y => ENNReal.ofReal (v n (x-y))) (fun _ _ => 0)))
    {r : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hr : Tendsto r atTop (𝓝 ρ))
    (h : ∀ n, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y n z)
        ∂(Q n : Measure (Ξ n))) = r n * ∫ y, g y ∂volume) :
    ∃ (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (N : ℕ), Tendsto a atTop (𝓝 1) ∧
      (∀ n : ℕ, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
        (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0))
          (dilatedSet (a (n+N)) (Y (n+N) z)) ∂(Q (n+N) : Measure (Ξ (n+N)))) =
          ρ * ∫ y, g y ∂volume) ∧
      Tendsto (fun n => (Q (n+N)).map (measurable_coordinate_config
        (fun z => dilatedSet (a (n+N)) (Y (n+N) z))
        (fun z => dilated_finite (ha (n+N)).ne' _ (hy (n+N) z))
        (dilated_measurable (ha (n+N)).ne' (Y (n+N)) (hY (n+N)))).aemeasurable) atTop
        (𝓝 (P.map (measurable_coordinate_config X hx hX).aemeasurable)) ∧
      (∃ (α : Measure (Fin 2 → Fin d → ℝ)) (β : ℕ → Measure (Fin 2 → Fin d → ℝ)),
        IsLocallyFiniteMeasure α ∧ (∀ n, IsLocallyFiniteMeasure (β n)) ∧
        (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          (∫ y, f y ∂α) = ∫ uSample, observable f (X uSample) ∂(P : Measure Ω)) ∧
        (∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          (∫ y, f y ∂β n) = ∫ uSample, observable f (dilatedSet (a (n+N)) (Y (n+N) uSample))
            ∂(Q (n+N) : Measure (Ξ (n+N)))) ∧
        Tendsto (fun n => momentCoordinates (β n)) atTop (𝓝 (momentCoordinates α))) ∧
      ∀ n : ℕ,
        let i := n+N
        let S := fun x => T i ((a i)⁻¹ • x)
        let D := fun uSample => dilatedSet (a i) (Y i uSample)
        Measurable S.uncurry ∧
        (∀ x, MeasurePreserving (S x) (Q i : Measure (Ξ i)) (Q i : Measure (Ξ i))) ∧
        (∀ x uSample y, y ∈ D (S x uSample) ↔ x + y ∈ D uSample) ∧
        (∀ A : Set (Ξ i), MeasurableSet A → (∀ x, S x ⁻¹' A =ᵐ[(Q i : Measure (Ξ i))] A) →
          (Q i : Measure (Ξ i)) A = 0 ∨ (Q i : Measure (Ξ i)) Aᶜ = 0) ∧
        ∃ (z' : ℝ≥0∞) (w : Space d → ℝ), z' = z i * ENNReal.ofReal ((a i ^ d)⁻¹) ∧
          0 < z' ∧ z' ≠ ∞ ∧ (∀ x, w x = v i ((a i)⁻¹ • x)) ∧ ContDiff ℝ ∞ w ∧
          HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 (M i)) ∧ (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧
          ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
            Resamples (Q i : Measure (Ξ i)) (fun uSample => (coordinateConfig (D uSample)
              (dilated_finite (ha i).ne' _ (hy i uSample))).val) t (volume.restrict t) z'
              (field (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0))
              (interaction (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0)) := by
  obtain ⟨a,ha,N,hta,hρ',hw,_,ht⟩ := normalized_laws P Q X Y hx hy hX hY hi1 hm1 hi2 hm2 hl hρ hr h
  refine ⟨a,ha,N,hta,hρ',hw,?_,?_⟩
  · refine vague_factorial_moments (Ξ := fun n => Ξ (n+N)) X
      (fun n uSample => dilatedSet (a (n+N)) (Y (n+N) uSample)) (fun n => (Q (n+N) : Measure (Ξ (n+N))))
      hx (fun n uSample => dilated_finite (ha _).ne' _ (hy _ uSample)) hx2 ?_ ht
    intro n f hf hs
    exact dilated_integrable (Y (n+N)) (ha (n+N)).ne' (hi2 (n+N)) hf hs
  · intro n
    let i := n + N
    obtain ⟨hp,he⟩ := dilated_ergodic (T i) (ha i).ne' (hTp i) (hE i)
    exact ⟨dilated_action_measurable (hTm i) (a i),hp,dilated_translation (Y i) (T i)
      (hT i) (ha i).ne',he,normalized_resampling (Y i) (hy i) (ha i) (hz i) (hzf i)
      (hv i) (hvc i) (hvb i) (hvr i) (hD i)⟩

#print axioms normalized_gibbs_laws

end Paper2.Period
