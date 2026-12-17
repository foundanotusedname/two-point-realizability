import Pilot.Paper2Full.RadialProposalLimit
import Pilot.Paper2Full.RadialVanishingGNZ

/-! Convergence of the expected window count against a bounded continuous
configuration test, with its limit identified as the insertion integral.
Neither convergence of counts nor boundary regularity of the test window
is assumed in this step. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.WindowGNZ Paper2.FiniteGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3300000
variable {d : ℕ}

theorem observed_locally_finite (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ)
    (P : Measure (Box (Space d))) : ∀ᵐ ξ ∂observedLaw A M P, IsLocallyFiniteMeasure ξ := by
  rw [observedLaw,ae_map_iff fromOrigin_measurable.aemeasurable (window_local_locus d)]
  exact ae_of_all _ fun p => fill_finite (η:=0) inferInstance (fun i => p.2.2 i - p.1)

theorem vanishing_loss_limit {L R e : ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (hr : Tendsto R atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n, L n ≤ R n ∧ R n ≤ L n + e n) : Tendsto L atTop (𝓝 r) := by
  apply tendsto_order.2
  constructor
  · intro b hbr
    have ht := (tendsto_const_nhds (x:=b)).add he
    rw [add_zero] at ht
    filter_upwards [ht.eventually_lt hr hbr] with n hn
    exact lt_of_not_ge fun h => not_le_of_gt hn ((hb n).2.trans (add_le_add h le_rfl))
  · intro b hrb
    filter_upwards [hr.eventually (gt_mem_nhds hrb)] with n hn
    exact lt_of_le_of_lt (hb n).1 hn

theorem observed_count_limit (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hc : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y)
    {s K : Set (Space d)} (hs : MeasurableSet s) (hK : IsCompact K) (hin : s ⊆ K)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H)
    (ht : Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ ξ, H ξ ≤ C) :
    let P := fun n => law (volume.restrict (latticeBox A (ψ n+1))) z (fun _ => 1) (repulsion v)
    let R := fun n => observedLaw A (ψ n+1) (P n)
    (∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂ R n) atTop (𝓝 (∫ ξ, F ξ ∂Q))) →
    Tendsto (fun n => ∫⁻ ξ, ξ s * H ξ ∂ R n) atTop
      (𝓝 (∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂Q)) := by
  intro P R hw
  haveI hp : ∀ n, IsProbabilityMeasure (P n) := by
    intro n
    haveI : IsFiniteMeasure (volume.restrict (latticeBox A (ψ n+1))) := by
      constructor
      rw [Measure.restrict_apply_univ,latticeBox_volume A ha]
      exact ENNReal.ofReal_lt_top
    obtain ⟨hk,_,bk⟩ := repulsion_data hv hr
    exact law_probability _ measurable_const hk (partition_ne_top _ hz (fun _ => le_rfl) bk)
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun n => observed_probability A ha (Nat.succ_pos _) _
  have hf : volume s ≠ ∞ := ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono hin)
  obtain ⟨e,he,h⟩ := insertion_defect A ha hz hv hr hs hK hin hC hψ
  exact vanishing_loss_limit (proposal_limit R Q (fun n => observed_locally_finite A _ (P n))
    hw hz hv hc hn hf hh ht hC hb) he (fun n => h n H hh hb)

#print axioms observed_locally_finite
#print axioms vanishing_loss_limit
#print axioms observed_count_limit
end Paper2.Selection
end
