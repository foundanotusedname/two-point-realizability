import Pilot.Paper2Full.PeriodClosure

/-! Paper 2, Theorem 1. All orientations and locally finite configurations carry
canonical Borel structures. The second moment assumption uses bounded Borel windows. -/
open Paper2.Selection Metric Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal ContDiff
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 9400000

local instance closureOrientationSpace (d : ℕ) : MeasurableSpace (Orientation (Fin d)) := borel _
local instance closureOrientationBorel (d : ℕ) : BorelSpace (Orientation (Fin d)) := ⟨rfl⟩
local instance closureConfigurationSpace (d : ℕ) : MeasurableSpace (LocalConfig d) := borel _
local instance closureConfigurationBorel (d : ℕ) : BorelSpace (LocalConfig d) := ⟨rfl⟩

theorem radial_gibbs_weak_closure {d : ℕ} (hd : 2 ≤ d) (Q : Measure (Measure (Space d)))
    [IsProbabilityMeasure Q] (hl : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    (hs : ∀ᵐ ξ ∂Q, ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S)
    (hp : ∀ w : Space d, Q.map (fun ξ => ξ.map (fun y => w+y)) = Q)
    {ρ : ℝ} (hr : 0 < ρ) (hmean : Q.bind id = ENNReal.ofReal ρ • volume)
    (hi : ∀ C : Set (Space d), MeasurableSet C → Bornology.IsBounded C → Integrable (fun ξ => (ξ C).toReal ^ 2) Q) :
    ∃ B : ProbabilityMeasure (SimpleSpace d), (B : Measure (SimpleSpace d)).map Subtype.val = Q ∧
    ∃ (ν : Measure (Orientation (Fin d))) (hν : IsProbabilityMeasure ν)
      (P : ℕ → ProbabilityMeasure (SimpleSpace d)) (Y : ℕ → SimpleSpace d → Set (Fin d → ℝ))
      (hy : ∀ n u, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y n u ∩ C).Finite)
      (hm : ∀ n, Measurable (fun u => coordinateConfig (Y n u) (hy n u))),
      (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ C : Set (Measure (Space d)), MeasurableSet C →
        (ν.prod (B : Measure (SimpleSpace d))).map (fun z => (coordinateConfig (orientedSet simpleRead z)
          (orientedSet_finite simpleRead simpleRead_finite z)).val) C =
            ∫⁻ U, Q.map (fun ξ => ξ.map (orientPoint U)) C ∂ν) ∧
      (∀ n, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
        (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y n z)
          ∂(P n : Measure (SimpleSpace d))) = ρ * ∫ y, g y ∂volume) ∧
      Tendsto (fun n => (P n).map (hm n).aemeasurable) atTop
        (𝓝 (ProbabilityMeasure.map (⟨ν.prod (B : Measure (SimpleSpace d)),by letI := hν; infer_instance⟩ : ProbabilityMeasure (Orientation (Fin d) × SimpleSpace d))
          (measurable_coordinate_config (orientedSet simpleRead) (orientedSet_finite simpleRead simpleRead_finite)
            (fun _ h s => oriented_test_measurable simpleRead simpleRead_finite
              (measurable_from_counts simpleRead simpleRead_finite simpleRead_measurable).1 h s)).aemeasurable)) ∧
      (∃ (α : Measure (Fin 2 → Fin d → ℝ)) (β : ℕ → Measure (Fin 2 → Fin d → ℝ)),
        IsLocallyFiniteMeasure α ∧ (∀ n, IsLocallyFiniteMeasure (β n)) ∧
        (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          (∫ y, f y ∂α) = ∫ uSample, observable f (orientedSet simpleRead uSample) ∂ν.prod (B : Measure (SimpleSpace d))) ∧
        (∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          (∫ y, f y ∂β n) = ∫ uSample, observable f (Y n uSample) ∂(P n : Measure (SimpleSpace d))) ∧
        Tendsto (fun n => momentCoordinates (β n)) atTop (𝓝 (momentCoordinates α))) ∧
      ∀ n, ∃ S : (Fin d → ℝ) → SimpleSpace d → SimpleSpace d,
        Measurable S.uncurry ∧
        (∀ x, MeasurePreserving (S x) (P n : Measure (SimpleSpace d)) (P n : Measure (SimpleSpace d))) ∧
        (∀ x uSample y, y ∈ Y n (S x uSample) ↔ x + y ∈ Y n uSample) ∧
        (∀ A : Set (SimpleSpace d), MeasurableSet A →
          (∀ x, S x ⁻¹' A =ᵐ[(P n : Measure (SimpleSpace d))] A) →
          (P n : Measure (SimpleSpace d)) A = 0 ∨ (P n : Measure (SimpleSpace d)) Aᶜ = 0) ∧
        (let L := (P n : Measure (SimpleSpace d)).map (fun u => (coordinateConfig (Y n u) (hy n u)).val)
         IsProbabilityMeasure L ∧
         (∀ᵐ ξ ∂L, IsLocallyFiniteMeasure ξ ∧
           ∃ T : Set (Space d), T.Countable ∧ ξ = Measure.count.restrict T) ∧
         L.bind id = ENNReal.ofReal ρ • volume ∧
         (∀ w : Space d, L.map (fun ξ => ξ.map (fun y => w+y)) = L) ∧
         (∀ C : Set (Measure (Space d)), MeasurableSet C →
           (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' C =ᵐ[L] C) →
           L C = 0 ∨ L Cᶜ = 0)) ∧
        ∃ (z : ℝ≥0∞) (w : Space d → ℝ) (M : ℝ), 0 < z ∧ z ≠ ∞ ∧ ContDiff ℝ ∞ w ∧
          HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 M) ∧ (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧
          (∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ r, u r ∈ Icc 0 M) ∧
            (∀ r, u (-r) = u r) ∧ (∀ x, w x = u ‖x‖)) ∧
          (P n : Measure (SimpleSpace d)).map (fun u => (coordinateConfig (Y n u) (hy n u)).val)
            ∈ extremePoints ℝ≥0∞ (stationaryFamily z w) ∧
          ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
            Resamples (P n : Measure (SimpleSpace d)) (fun uSample => (coordinateConfig (Y n uSample)
              (hy n uSample)).val) t (volume.restrict t) z (rateField w) (repulsion w) ∧
            Resamples ((P n : Measure (SimpleSpace d)).map (fun u => (coordinateConfig (Y n u)
              (hy n u)).val)) id t (volume.restrict t) z (rateField w) (repulsion w) := by
  exact weak_closure_exact_intensity hd Q hl hs hp hr hmean
    (fun C hC => hi C hC.measurableSet hC.isBounded)

#print axioms radial_gibbs_weak_closure
end Paper2.Period
