import Pilot.Paper2Full.RadialDLRLimit
import Pilot.Paper2Full.RadialStationaryClass
import Pilot.Paper2Full.RadialStationaryPass
import Pilot.Paper2Full.PeriodCompactFourth
import Pilot.Paper2Full.PeriodDLRCompact

/-! At a fixed positive temperature the stationary Gibbs family is
sequentially compact. A positive short-distance penalty supplies the
uniform moment bounds needed by the weak closedness argument. -/
open Set Metric MeasureTheory Filter Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
  Paper2.Period
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 5400000
variable {d : ℕ}

theorem stationary_family_compact {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hc : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y)
    {H : ℝ} (hh : 0 ≤ H) {r : ℝ} (hpos : 0 < r)
    (hsmall : ∀ a : Space d, ∀ x ∈ ball a r, ∀ y ∈ ball a r, v (x-y) = 10*H)
    (P : ℕ → Measure (Measure (Space d)))
    (hp : ∀ n, P n ∈ stationaryFamily (ENNReal.ofReal (Real.exp H)) v) :
    ∃ Q ∈ stationaryFamily (ENNReal.ofReal (Real.exp H)) v, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ F : Measure (Space d) → ℝ, Measurable F →
        Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
        Tendsto (fun n => ∫ ξ, F ξ ∂P (ψ n)) atTop (𝓝 (∫ ξ, F ξ ∂Q)) := by
  let z := ENNReal.ofReal (Real.exp H)
  haveI : ∀ n, IsProbabilityMeasure (P n) := fun n => (hp n).1
  have hl : ∀ n, ∀ᵐ ξ ∂P n, IsLocallyFiniteMeasure ξ := fun n => (hp n).2.1
  have hd : ∀ n, ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (P n) id s (volume.restrict s) z (rateField v) (repulsion v) := fun n => (hp n).2.2.2
  have h4 := dlr_compact_fourth P (fun _ => id) (fun _ => measurable_id) hl (fun _ => v)
    (fun _ => hv) (fun _ => hr) (fun _ => H) (fun _ => hh) hpos (fun _ => hsmall) hd
  obtain ⟨R,ψ,hR,hψ,hL,hw⟩ := dlr_compact_subsequence P (fun _ => id) (fun _ => measurable_id)
    hl (fun _ => z) (fun _ => v) (fun _ => hv) hd h4
  simp only [Measure.map_id] at h4 hw
  haveI : IsProbabilityMeasure R := hR
  let Q := R.map readListing
  haveI hQ : IsProbabilityMeasure Q := isProbabilityMeasure_map (readListing_measurable d).aemeasurable
  have hq : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ :=
    (ae_map_iff (readListing_measurable d).aemeasurable (window_local_locus d)).mpr hL
  haveI : ∀ n, IsProbabilityMeasure (P (ψ n)) := fun n => (hp (ψ n)).1
  refine ⟨Q,⟨hQ,hq,?_,?_⟩,ψ,hψ,hw⟩
  · exact stationary_weak_limit (fun n => P (ψ n)) Q hq (fun n => (hp (ψ n)).2.2.1) hw
  · refine dlr_limit_update (fun n => P (ψ n)) R (fun n => hl (ψ n)) hL ENNReal.ofReal_ne_top
      hv hr hc hn (fun n => hd (ψ n)) ?_ hw
    intro K hk
    obtain ⟨M,hM,hb⟩ := h4 K hk
    exact ⟨M,hM,fun n => hb (ψ n)⟩

#print axioms stationary_family_compact
end Paper2.Selection
end
