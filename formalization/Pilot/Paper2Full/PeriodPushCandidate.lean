import Pilot.Paper2Full.RadialShiftInsert
import Pilot.Paper2Full.PeriodSimpleLaw
import Pilot.Paper2Full.PeriodLawUpdate
import Pilot.Paper2Full.PeriodFirstMeasure
import Pilot.Paper2Full.PeriodErgodicPush
import Pilot.Paper2Full.PeriodRadialProfile

/-! Pass every property of one approximant to its law on the evaluation sigma algebra. -/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Selection
open scoped ENNReal ContDiff
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 4000000
variable {d : ℕ} [Nonempty (Fin d)] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem push_candidate (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hm : Measurable (fun z => (coordinateConfig (X z) (hx z)).val))
    {ρ : ℝ} (hr : 0 < ρ)
    (hfirst : ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      (∫ u, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (X u) ∂P) = ρ * ∫ y, g y)
    (S : (Fin d → ℝ) → Ω → Ω) (hp : ∀ x, MeasurePreserving (S x) P P)
    (ht : ∀ x u y, y ∈ X (S x u) ↔ x + y ∈ X u)
    (he : ∀ A : Set Ω, MeasurableSet A → (∀ x, S x ⁻¹' A =ᵐ[P] A) → P A = 0 ∨ P Aᶜ = 0)
    (hd : ∃ (z : ℝ≥0∞) (w : Space d → ℝ) (M : ℝ), 0 < z ∧ z ≠ ∞ ∧ ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 M) ∧ (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧
      ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
        Resamples P (fun u => (coordinateConfig (X u) (hx u)).val) t (volume.restrict t) z
          (rateField w) (repulsion w)) :
        (let L := P.map (fun u => (coordinateConfig (X u) (hx u)).val)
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
          ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
            Resamples P (fun uSample => (coordinateConfig (X uSample)
              (hx uSample)).val) t (volume.restrict t) z (rateField w) (repulsion w) ∧
            Resamples (P.map (fun u => (coordinateConfig (X u)
              (hx u)).val)) id t (volume.restrict t) z (rateField w) (repulsion w) := by
  obtain ⟨z,w,M,hz,hzf,hc,hk,hbd,hrd,hu⟩ := hd
  refine ⟨⟨isProbabilityMeasure_map hm.aemeasurable,
    coordinate_law_simple _ X hx hm,coordinate_mean_measure X hx hm hr hfirst,
    coordinate_law_translation X hx hm S hp ht,
    coordinate_law_ergodic X hx hm S ht he⟩,z,w,M,hz,hzf,hc,hk,hbd,hrd,
    smooth_radial_profile hc hk hbd hrd,?_⟩
  intro t ht hb
  exact ⟨hu t ht hb,coordinate_law_resamples X hx hm hc.continuous hrd hzf ht hb (hu t ht hb)⟩

#print axioms push_candidate
end Paper2.Period
