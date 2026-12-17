import Pilot.Paper2Full.PeriodDLRExtreme
import Pilot.Paper2Full.PeriodPushCandidate
import Pilot.Paper2Full.PeriodHaarLaw
import Pilot.Paper2Full.PeriodRawTarget
import Pilot.Paper2Full.PeriodClosureAction

/-! Paper 2, weak closure at exact intensity for point-process laws. -/
open Paper2.Selection Metric
open scoped ENNReal ContDiff
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 9500000
variable {d : ℕ} [MeasurableSpace (Orientation (Fin d))] [BorelSpace (Orientation (Fin d))]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem weak_closure_exact_intensity (hd : 2 ≤ d) (Q : Measure (Measure (Space d)))
    [IsProbabilityMeasure Q] (hl : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    (hs : ∀ᵐ ξ ∂Q, ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S)
    (hp : ∀ w : Space d, Q.map (fun ξ => ξ.map (fun y => w+y)) = Q)
    {ρ : ℝ} (hr : 0 < ρ) (hmean : Q.bind id = ENNReal.ofReal ρ • volume)
    (hi : ∀ C : Set (Space d), IsCompact C → Integrable (fun ξ => (ξ C).toReal ^ 2) Q) :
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
  haveI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨B,hB⟩ := simple_space_law Q hl hs
  obtain ⟨h1,h2⟩ := measurable_from_counts simpleRead simpleRead_finite (simpleRead_measurable (d:=d))
  refine ⟨B,hB,?_⟩
  obtain ⟨ν,hν,P,Y,hy,hm,hleft,hfirst,hweak,hpair,hall⟩ :=
    closure_from_action simpleRead simpleRead_finite simpleShift (simpleShift_preserving hB hp)
      (simpleShift_measurable d) simpleShift_action (fun r _ => target_mass_integrable hB hi r)
      h1 h2 hr (target_first_mean hB hr hmean)
  refine ⟨ν,hν,P,Y,hy,hm,hleft,fun _ hC => oriented_law_apply ν hB hC,hfirst,hweak,hpair,?_⟩
  intro n
  obtain ⟨S,hs',hp',ht',he',hupdate⟩ := hall n
  have hm' : Measurable (fun u => (coordinateConfig (Y n u) (hy n u)).val) :=
    measurable_config_val.comp (hm n)
  obtain ⟨hL,z,w,M,hz,hzf,hc,hk,hb,hrd,hprof,hD⟩ :=
    push_candidate (Y n) (hy n) hm' hr (hfirst n) S hp' ht' he' hupdate
  refine ⟨S,hs',hp',ht',he',hL,z,w,M,hz,hzf,hc,hk,hb,hrd,hprof,?_,hD⟩
  exact stationary_dlr_extreme hL.1 (hL.2.1.mono fun _ h => h.1) hL.2.2.2.1 hL.2.2.2.2
    (fun t hmT hbT => (hD t hmT hbT).2)

#print axioms weak_closure_exact_intensity
end Paper2.Period
