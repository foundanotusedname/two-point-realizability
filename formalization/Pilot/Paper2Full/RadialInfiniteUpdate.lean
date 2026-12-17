import Pilot.Paper2Full.RadialAllTests
import Pilot.Paper2Full.RadialLimitCount

/-! The infinite-volume Gibbs update on the actual weak limit. No
insertion equation, resampling formula or moment convergence is assumed.
The input moment estimate is the fourth power of the particle number in
one fixed-radius ball of the unshifted finite Gibbs sample. -/
open Set MeasureTheory Filter Metric Paper3.PoissonMarked Paper2.WindowGNZ Paper2.FiniteGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem infinite_window_update (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hc : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (Q : Measure Ω) [IsProbabilityMeasure Q]
    {Z : Ω → Measure (Space d)} (hm : Measurable Z)
    (hl : ∀ᵐ ω ∂Q, IsLocallyFiniteMeasure (Z ω))
    (hx : ∀ᵐ ω ∂Q, ∃ S : Set (Space d), S.Countable ∧ Z ω = Measure.count.restrict S)
    {r : ℝ} (hpos : 0 < r) {D : ℝ≥0∞} (hD : D ≠ ∞) :
    let P := fun n => law (volume.restrict (latticeBox A (ψ n+1))) z (fun _ => 1) (repulsion v)
    let R := fun n => observedLaw A (ψ n+1) (P n)
    (∀ n, ∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2:ℝ≥0∞)^4 ∂P n) ≤ D) →
    (∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂ R n) atTop (𝓝 (∫ ξ, F ξ ∂Q.map Z))) →
    ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (Q.map Z) id s (volume.restrict s) z (rateField v) (repulsion v) := by
  intro P R h4 hw s hs hb
  obtain ⟨b,hb'⟩ := hb.subset_closedBall (0 : Space d)
  have hk := isCompact_closedBall (0 : Space d) b
  haveI : IsProbabilityMeasure (Q.map Z) := isProbabilityMeasure_map hm.aemeasurable
  have ht : volume s ≠ ∞ := ne_top_of_le_ne_top hk.measure_lt_top.ne (measure_mono hb')
  have hL := (mapped_window_counts Q hm hl hx hs hk hb').1
  refine mapped_radial_resamples Q hm hl hx hs hk hb' hv hr hz ?_
  apply extend_insertion_tests (Q.map Z) hL hs ht hz hv
  intro H hh hct hB
  exact continuous_window_equation A ha hz hv hr hc hn hψ (Q.map Z) hpos hD h4 hw H hh hct hB s hs

#print axioms infinite_window_update
end Paper2.Selection
end
