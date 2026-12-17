import Pilot.Paper2Full.RadialStationaryDLR
import Pilot.Paper2Full.RadialErgodicChoice
import Pilot.Paper2Full.RadialCorePenalty

/-! Existence of the ergodic states for a generic template. Only the
template and a positive tolerance are given. Each law has all Borel
window updates at its own potential and activity and meets the target
first-moment lower bound before strengthening the repulsion. -/
open Set Metric Filter Paper2.Period MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
open scoped ENNReal Topology Classical ContDiff
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 6400000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem ergodic_template_laws {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j : ℕ in atTop, ∃ (v : Space d → ℝ) (P : Measure (Measure (Space d))),
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ (DistSet V) ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      (∀ a : Space d, ∀ x ∈ ball a r, ∀ y ∈ ball a r, v (x-y) = 10*(j:ℝ)^2) ∧
      IsProbabilityMeasure P ∧ (∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) ∧
      (∀ w : Space d, P.map (fun ξ => ξ.map (fun y => w+y)) = P) ∧
      (∀ A : Set (Measure (Space d)), MeasurableSet A →
        (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' A =ᵐ[P] A) →
        P A = 0 ∨ P Aᶜ = 0) ∧
      (∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
        Resamples P id s (volume.restrict s) (ENNReal.ofReal (Real.exp ((j:ℝ)^2)))
          (rateField v) (repulsion v)) ∧
      ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
        (∫ y, f y) = 1 → ENNReal.ofReal ((m:ℝ)/|(basis V).det| - η) ≤
          ∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (f y) ∂ξ ∂P := by
  obtain ⟨r,hr,hcore⟩ := eventual_core_penalty hv
  refine ⟨r,hr,?_⟩
  filter_upwards [hcore,stationary_dlr_limit hv hη] with j hj hlimit
  obtain ⟨v,hv',hs,hb,hrad,hbad,hzero,_,Q,_,_,_,_,hl,hp,hm,hshift,hd,_⟩ := hlimit
  have hL : ∀ᵐ ξ ∂Q.map readListing, IsLocallyFiniteMeasure ξ :=
    (ae_map_iff (readListing_measurable d).aemeasurable (window_local_locus d)).mpr hl
  have hQ : Q.map readListing ∈ stationaryFamily (ENNReal.ofReal (Real.exp ((j:ℝ)^2))) v :=
    ⟨hp,hL,hshift,hd⟩
  obtain ⟨P,hP,he,hdom⟩ := choose_ergodic_state hv'.continuous hrad hs (fun x => (hb x).1)
    (sq_nonneg (j:ℝ)) hr (hj v hbad) hQ
  refine ⟨v,P,hv',hs,hb,hrad,hbad,hzero,hj v hbad,hP.1,hP.2.1,hP.2.2.1,he,hP.2.2.2,?_⟩
  intro f hf hfs hn h1
  exact (hm f hf hfs hn h1).trans (hdom f hf hfs hn)

#print axioms ergodic_template_laws
end Paper2.Selection
end
