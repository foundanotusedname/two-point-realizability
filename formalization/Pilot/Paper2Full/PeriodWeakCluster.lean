import Pilot.Paper2Full.PeriodMeasurableLaw
import Pilot.Paper2Full.PeriodObservationLaw
import Pilot.Paper2Full.PeriodCountFourth
import Pilot.Paper2Full.PeriodSingleLimit
import Pilot.Paper2Full.PeriodPairWeak

/-!
# Joint identification of the three tests in the diagonal argument

The same weakly convergent subsequence works for every first and second
factorial kernel and every Laplace test. The approximants have fourth
count moments bounded on each compact set. Only integrability of the
statistics is required of the limiting configuration.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3800000
variable {Ω : Type} {d : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem weak_cluster_moments (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (hX : Measurable (fun z => (coordinateConfig (X z) (hx z)).val))
    (hY : ∀ n, Measurable (fun z => (coordinateConfig (Y n z) (hy n z)).val))
    (h4 : ∀ C : Set (Space d), IsCompact C → ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ C)^4 ∂(P n).map (fun z => (coordinateConfig (Y n z) (hy n z)).val)) ≤ B)
    (hi1 : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (X z)) μ)
    (hi2 : ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (X z)) μ)
    (hj1 : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (P n))
    (hj2 : ∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (P n))
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂(P n).map (fun z => (coordinateConfig (Y n z) (hy n z)).val))
        atTop (𝓝 (∫ ξ, F ξ ∂μ.map (fun z => (coordinateConfig (X z) (hx z)).val)))) :
    (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop (𝓝 (∫ z, observable f (X z) ∂μ))) ∧
    (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop (𝓝 (∫ z, observable f (X z) ∂μ))) ∧
    (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ z, Real.exp (-observable f (Y n z)) ∂P n) atTop
        (𝓝 (∫ z, Real.exp (-observable f (X z)) ∂μ))) := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  have ht := transfer_observation_law (μ := μ) P (fun z => coordinateConfig (X z) (hx z))
    (fun n z => coordinateConfig (Y n z) (hy n z)) hX hY hw
  have hb := coordinate_fourth P Y hy hY h4
  exact ⟨fun f hf hs => first_expectation_limit P X Y hx hy hb hf hs (hi1 f hf hs)
      (fun n => hj1 n f hf hs) ht,
    fun f hf hs => weak_pair_expectation_limit P X Y hx hy hb hf hs (hi2 f hf hs)
      (fun n => hj2 n f hf hs) ht,
    fun _ hf hs hn => laplace_expectation_limit P X Y hx hy hf hs hn ht⟩

#print axioms weak_cluster_moments
end Paper2.Period
