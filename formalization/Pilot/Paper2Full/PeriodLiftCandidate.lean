import Pilot.Paper2Full.PeriodSimpleIntensity
import Pilot.Paper2Full.PeriodSimpleDLR
import Pilot.Paper2Full.PeriodDLRSimple
import Pilot.Paper2Full.RadialRateIntensity

/-! Transport the stationary DLR law, ergodicity and insertion rate to simple samples. -/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Selection
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3100000
variable {d : ℕ} [Nonempty (Fin d)]

theorem lift_radial_candidate {P : Measure (Measure (Space d))} [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (hp : ∀ w : Space d, P.map (fun ξ => ξ.map (fun y => w+y)) = P)
    (he : ∀ C : Set (Measure (Space d)), MeasurableSet C →
      (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' C =ᵐ[P] C) →
      P C = 0 ∨ P Cᶜ = 0)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (hd : ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples P id s (volume.restrict s) z (rateField v) (repulsion v))
    {r : ℝ} (hlo : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      (∫ y, f y) = 1 → ENNReal.ofReal r ≤ ∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (f y) ∂ξ ∂P) :
    ∃ (B : ProbabilityMeasure (SimpleSpace d)) (R : ℝ), r ≤ R ∧
      (∀ x, MeasurePreserving (simpleShift x) (B : Measure (SimpleSpace d)) (B : Measure (SimpleSpace d))) ∧
      (∀ A : Set (SimpleSpace d), MeasurableSet A →
        (∀ x, simpleShift x ⁻¹' A =ᵐ[(B : Measure (SimpleSpace d))] A) →
        (B : Measure (SimpleSpace d)) A = 0 ∨ (B : Measure (SimpleSpace d)) Aᶜ = 0) ∧
      (∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
        Resamples (B : Measure (SimpleSpace d)) (fun u => (coordinateConfig (simpleRead u)
          (simpleRead_finite u)).val) s (volume.restrict s) z (rateField v) (repulsion v)) ∧
      ∀ f : (Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        (∫ u, observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u)
          ∂(B : Measure (SimpleSpace d))) = R * ∫ y, f y := by
  let p (x y : Space d) := ENNReal.ofReal (v (x-y))
  let q (_ _ : Space d) : ℝ≥0∞ := 0
  have hm : Measurable (Function.uncurry p) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hq : Measurable (Function.uncurry q) := measurable_const
  have hsp (a b : Space d) : p a b = p b a := congrArg ENNReal.ofReal (hr _ _ (norm_sub_rev _ _))
  have hs := diffuse_dlr_simple (z:=z) hl hm hq hsp (fun _ _ => rfl) hd
  obtain ⟨B,hB,hstat,herg,hupdate⟩ := simple_space_dlr P hl hs hp he hd
  have hf : (∫⁻ ξ, originRate z v ξ ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top hz
    exact (lintegral_mono (originRate_bound z v)).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  have hmean := fun (g : Space d → ℝ) (hc : Continuous g) (hk : HasCompactSupport g) (hn : ∀ x, 0 ≤ g x) =>
    intensity_from_rate hl hp hv hr hd hc hk hn
  exact ⟨B,_,rate_lower_from_unit hmean hlo hf,hstat,herg,hupdate,simpleRead_signed_mean hB hf hmean⟩

#print axioms lift_radial_candidate
end Paper2.Period
