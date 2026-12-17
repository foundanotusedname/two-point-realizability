import Pilot.Paper2Full.RadialRawWindow
import Pilot.Paper2Full.RadialSpatialMeasures
import Pilot.Paper2Full.RadialCutoffComparison

/-! The limit insertion equation for all Borel windows and bounded
continuous configuration tests. The law is the same vague limit as in
the compactness argument. Only the approximating boxes need a moment
bound, on balls of one fixed positive radius. -/
open Set MeasureTheory Filter Metric Paper3.PoissonMarked Paper2.WindowGNZ Paper2.FiniteGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3800000
variable {d : ℕ}

theorem continuous_window_equation (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hc : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    {r : ℝ} (hpos : 0 < r) {D : ℝ≥0∞} (hD : D ≠ ∞) :
    let P := fun n => law (volume.restrict (latticeBox A (ψ n+1))) z (fun _ => 1) (repulsion v)
    let R := fun n => observedLaw A (ψ n+1) (P n)
    (∀ n, ∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2:ℝ≥0∞)^4 ∂P n) ≤ D) →
    (∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂ R n) atTop (𝓝 (∫ ξ, F ξ ∂Q))) →
    ∀ H : Measure (Space d) → ℝ≥0∞, Measurable H →
      Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal) →
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ξ, H ξ ≤ C) →
      ∀ s : Set (Space d), MeasurableSet s →
      (∫⁻ ξ, ξ s * H ξ ∂Q) = ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂Q := by
  intro P R hm hw H hh ht hb s hs
  obtain ⟨C,hC,hb⟩ := hb
  haveI hp : ∀ n, IsProbabilityMeasure (P n) := by
    intro n
    haveI : IsFiniteMeasure (volume.restrict (latticeBox A (ψ n+1))) := by
      constructor
      rw [Measure.restrict_apply_univ,latticeBox_volume A ha]
      exact ENNReal.ofReal_lt_top
    obtain ⟨hk,_,bk⟩ := repulsion_data hv hr
    exact law_probability _ measurable_const hk (partition_ne_top _ hz (fun _ => le_rfl) bk)
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun n => observed_probability A ha (Nat.succ_pos _) _
  haveI : IsLocallyFiniteMeasure (proposalSpatial Q z v H) := proposalSpatial_local Q hz v hC hb
  suffices he : countSpatial Q H = proposalSpatial Q z v H by
    rw [← countSpatial_apply Q hh hs,he,proposalSpatial_apply Q z v H hs]
  apply compact_open_identification
  intro K U hk hu hku hU
  obtain ⟨B,hB,hUB⟩ := hU
  obtain ⟨M,hM,hbound⟩ := uniform_compact_fourth hB hpos hD
  have h4 (n : ℕ) : (∫⁻ ξ, (ξ U)^4 ∂ R n) ≤ M := by
    refine le_trans ?_ (hbound A ha _ (Nat.succ_pos (ψ n)) (P n) (hm n))
    exact lintegral_mono fun ξ => pow_le_pow_left' (measure_mono hUB) 4
  rw [countSpatial_apply Q hh hk.measurableSet,countSpatial_apply Q hh hu.measurableSet,
    proposalSpatial_apply Q z v H hk.measurableSet,proposalSpatial_apply Q z v H hu.measurableSet]
  exact weighted_count_comparison R Q hw hh ht hC hb hk hu hku hM h4
    (observed_count_limit A ha hz hv hr hc hn hk.measurableSet hk (Subset.rfl) hψ Q hh ht hC hb hw)
    (observed_count_limit A ha hz hv hr hc hn hu.measurableSet hB hUB hψ Q hh ht hC hb hw)

#print axioms continuous_window_equation
end Paper2.Selection
end
