import Pilot.Paper2Full.RadialMassLimit
import Pilot.Paper2Full.RadialInfiniteUpdate
import Pilot.Paper2Full.PeriodStationaryRaw
import Pilot.Paper2Full.RadialGibbsLimit

/-! Positive-temperature stationary Gibbs states before the selection of
an ergodic component. The state and the lower intensity are simultaneous
and refer to one subsequential limit at the chosen fixed potential. -/
open Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.WindowGNZ Paper2.FiniteGNZ Paper2.Period
open scoped Classical ENNReal Topology ContDiff
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 5000000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem stationary_dlr_limit {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∃ v : Space d → ℝ,
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ (DistSet V) ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      let A := basis V
      let s := fun n : ℕ => latticeBox A (n+1)
      let P := fun n => law (volume.restrict (s n)) (ENNReal.ofReal (Real.exp ((j:ℝ)^2)))
        (fun _ => 1) (repulsion v)
      (∀ n, IsProbabilityMeasure (P n) ∧ (m:ℝ)/|A.det| - η <
        (∫⁻ x, (x.1:ℝ≥0∞) ∂P n).toReal/(volume (s n)).toReal) ∧
      ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
        (∀ᵐ u ∂Q, ∃ S : Set (Space d), S.Countable ∧ readListing u = Measure.count.restrict S) ∧
        (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) ∧ IsProbabilityMeasure (Q.map readListing) ∧
        (∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
          (∫ y, f y) = 1 → ENNReal.ofReal ((m:ℝ)/|A.det| - η) ≤
            ∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (f y) ∂ξ ∂Q.map readListing) ∧
        (∀ w : Space d, (Q.map readListing).map (fun ξ => ξ.map (fun z => w+z)) = Q.map readListing) ∧
        (∀ B : Set (Space d), MeasurableSet B → Bornology.IsBounded B →
          Resamples (Q.map readListing) id B (volume.restrict B) (ENNReal.ofReal (Real.exp ((j:ℝ)^2)))
            (rateField v) (repulsion v)) ∧
        ∀ F : Measure (Space d) → ℝ, Measurable F →
          Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
          Tendsto (fun n => ∫ ξ, F ξ ∂observedLaw A (ψ n+1) (P (ψ n))) atTop
            (𝓝 (∫ ξ, F ξ ∂Q.map readListing)) ∧
          ∀ w : Space d, (∫ ξ, F (ξ.map (fun z => w+z)) ∂Q.map readListing) =
            ∫ ξ, F ξ ∂Q.map readListing := by
  filter_upwards [gibbs_observation_limit hv hη] with j hj
  obtain ⟨v,hv',hs,hb,hr,hbad,hzero,hd,⟨a,C,ha',hc,hm⟩,Q,ψ,hQ,hψ,hsimple,hl,hp,hw⟩ := hj
  refine ⟨v,hv',hs,hb,hr,hbad,hzero,hd,Q,ψ,hQ,hψ,hsimple,hl,hp,?_,?_,?_,hw⟩
  · haveI : IsProbabilityMeasure (Q.map readListing) := hp
    have ha : IsUnit (basis V).det := prefix_invertible V hv
    exact mass_limit_lower (basis V) ha (z:=ENNReal.ofReal (Real.exp ((j:ℝ)^2)))
      ENNReal.ofReal_ne_top hv'.continuous hr hψ ha' hc (Q.map readListing)
      (fun n => (hd (ψ n)).1) (fun n => (hd (ψ n)).2.le) (fun n => hm (ψ n))
      (fun F hf ht hB => (hw F hf ht hB).1)
  · haveI : IsProbabilityMeasure (Q.map readListing) := hp
    have hL : ∀ᵐ ξ ∂Q.map readListing, IsLocallyFiniteMeasure ξ :=
      (ae_map_iff (readListing_measurable d).aemeasurable (window_local_locus d)).mpr hl
    exact raw_translation_invariant hL (fun F hf ht hB => (hw F hf ht hB).2)
  · haveI : IsProbabilityMeasure Q := hQ
    exact infinite_window_update (basis V) (prefix_invertible V hv) (z:=ENNReal.ofReal (Real.exp ((j:ℝ)^2)))
      ENNReal.ofReal_ne_top hv'.continuous hr hs (fun x => (hb x).1) hψ Q (readListing_measurable d)
      hl hsimple ha' hc (fun n => hm (ψ n)) (fun F hf ht hB => (hw F hf ht hB).1)

#print axioms stationary_dlr_limit
end Paper2.Selection
end
