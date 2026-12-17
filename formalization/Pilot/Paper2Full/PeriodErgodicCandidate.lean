import Pilot.Paper2Full.PeriodLiftCandidate
import Pilot.Paper2Full.RadialErgodicWitness
import Pilot.Paper2Full.SaturationCells
import Pilot.Paper2Full.PeriodPenalty

/-! Ergodic approximants on one fixed simple sample space for each generic template. -/
open Set Metric Filter MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Selection Paper2.Saturation
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 6100000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem simple_candidates {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V) :
    ∃ (a : ℕ → ℕ) (v : ℕ → Space d → ℝ) (B : ℕ → ProbabilityMeasure (SimpleSpace d)) (R : ℕ → ℝ),
      Tendsto a atTop atTop ∧
      (∃ b : ℝ, 0 < b ∧ ∀ k x, ‖x‖ ≤ b/3 → v k x = 10*(a k:ℝ)^2) ∧
      (∀ k x, ‖x‖ ≤ (a k:ℝ) → (a k:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v k x = 10*(a k:ℝ)^2) ∧
      (∀ k, ContDiff ℝ ∞ (v k)) ∧ (∀ k, HasCompactSupport (v k)) ∧
      (∀ k x, v k x ∈ Icc 0 (10*(a k:ℝ)^2)) ∧ (∀ k x y, ‖x‖ = ‖y‖ → v k x = v k y) ∧
      (∀ k x, MeasurePreserving (simpleShift x) (B k : Measure (SimpleSpace d)) (B k : Measure (SimpleSpace d))) ∧
      (∀ k, ∀ A : Set (SimpleSpace d), MeasurableSet A →
        (∀ x, simpleShift x ⁻¹' A =ᵐ[(B k : Measure (SimpleSpace d))] A) →
        (B k : Measure (SimpleSpace d)) A = 0 ∨ (B k : Measure (SimpleSpace d)) Aᶜ = 0) ∧
      (∀ k, ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
        Resamples (B k : Measure (SimpleSpace d)) (fun u => (coordinateConfig (simpleRead u)
          (simpleRead_finite u)).val) s (volume.restrict s) (ENNReal.ofReal (Real.exp ((a k:ℝ)^2)))
          (rateField (v k)) (repulsion (v k))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, density V - ε ≤ R k) ∧
      ∀ k, ∀ f : (Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        (∫ u, observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u)
          ∂(B k : Measure (SimpleSpace d))) = R k * ∫ y, f y := by
  obtain ⟨b,hb,hcore⟩ := eventually_core_penalty hv
  have pick (k : ℕ) := ergodic_template_laws hv (η:=((k:ℝ)+1)⁻¹) (by positivity)
  choose r hr hex using pick
  have chooseIdx (k : ℕ) := ((eventually_ge_atTop k).and (hcore.and (hex k))).exists
  choose a hka hnear hchoice using chooseIdx
  choose v P hc hs hbnd hrad hbad hzero hsmall hprob hl hp he hd hlo using hchoice
  haveI : ∀ k, IsProbabilityMeasure (P k) := hprob
  have hlift (k : ℕ) := lift_radial_candidate (P:=P k) (hl k) (hp k) (he k) ENNReal.ofReal_ne_top
    (hc k).continuous (hrad k) (hd k) (hlo k)
  choose B R hR hstat herg hupdate hmean using hlift
  refine ⟨a,v,B,R,tendsto_atTop_mono hka tendsto_id,⟨b,hb,?_⟩,hbad,hc,hs,hbnd,hrad,
    hstat,herg,hupdate,eventual_intensity_lower hR,hmean⟩
  exact fun k => hnear k (v k) (hbad k)

#print axioms simple_candidates
end Paper2.Period
