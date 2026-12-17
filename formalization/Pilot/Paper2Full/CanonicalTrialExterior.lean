import Pilot.Paper2Full.JensenResample
import Pilot.Paper2Full.WeightedRate
import Pilot.Paper2Full.RateReal

/-! The trial average of the positive exterior field is a measurable test
of the exterior alone. Its first moment is bounded independently of the window. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1700000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {p : Space d → ℝ≥0∞}

theorem trial_exterior_version (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (hp : Measurable p) :
    ∃ B : Measure (Space d) → ℝ≥0∞, Measurable B ∧
      (∀ η, IsLocallyFiniteMeasure η → B η = ∫⁻ x, energySum p x η ∂ν) ∧
      (∀ (P' : Measure Ω) (Z' : Ω → Measure (Space d)) (ρ' : ℝ) (g' : Space d → ℝ),
        IsPair P' Z' ρ' g' → ∀ s' : Set (Space d),
        (∫⁻ ω, B ((Z' ω).restrict s'ᶜ) ∂P') ≤ (∫⁻ x, p x) * ENNReal.ofReal ρ') := by
  let r := fun y => ∫⁻ x, p (x-y) ∂ν
  have hxy : Measurable (Function.uncurry (fun x y => p (x-y))) := diff_meas hp
  have hr : Measurable r := hxy.lintegral_prod_left
  obtain ⟨B,hB,eB⟩ := measurable_version (measurable_id (α:=Measure (Space d)))
    (f:=fun _ y => r y) (hr.comp measurable_snd)
  refine ⟨B,hB,?_,?_⟩
  · intro η hη
    rw [eB _ hη]
    exact (lintegral_lintegral_swap (μ:=ν) (ν:=η) hxy.aemeasurable).symm
  intro P' Z' ρ' g' h s'
  have he : (∫⁻ y, r y) = ∫⁻ x, p x := by
    unfold r
    rw [← lintegral_lintegral_swap (μ:=ν) (ν:=volume) hxy.aemeasurable]
    simp_rw [lintegral_sub_left_eq_self p]
    simp
  refine le_trans (b:=(∫⁻ ω, ∫⁻ y, r y ∂Z' ω ∂P')) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [h.locallyFinite] with ω hω
    haveI : IsLocallyFiniteMeasure (Z' ω) := hω
    have hloc : IsLocallyFiniteMeasure ((Z' ω).restrict s'ᶜ) := Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
    exact (eB ((Z' ω).restrict s'ᶜ) hloc).trans_le
      (lintegral_mono' Measure.restrict_le_self (le_refl r))
  rw [first_test h.measurable h.first hr,he]

theorem trial_exterior_real (ν : Measure (Space d)) (hp : Measurable p)
    (η : Measure (Space d)) [SFinite η] {b : ℝ} (hb : 0 ≤ b)
    (he : (∫⁻ x, energySum p x η ∂ν) ≤ ENNReal.ofReal b) :
    (∫ x, (energySum p x η).toReal ∂ν) ≤ b := by
  have hmeas : Measurable (fun x => energySum p x η) :=
    (diff_meas hp).lintegral_prod_right (ν:=η)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have hf := ae_lt_top hmeas ht
  rw [integral_toReal hmeas.aemeasurable hf]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hb)

#print axioms trial_exterior_version
#print axioms trial_exterior_real
end Paper2.Canonical
end
