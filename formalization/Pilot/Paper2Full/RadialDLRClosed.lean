import Pilot.Paper2Full.RadialDLRInsertion
import Pilot.Paper2Full.RadialAllTests

/-! At fixed activity and potential the insertion equation passes to a
weak limit of genuine DLR laws. The compact-to-open comparison uses
the fourth moment bound on the approximating laws alone. -/
open Set Metric MeasureTheory Filter Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
open scoped Classical Topology ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3900000
variable {d : ℕ}

theorem dlr_closed_insertion (P : ℕ → Measure (Measure (Space d)))
    [∀ n, IsProbabilityMeasure (P n)] (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hl : ∀ n, ∀ᵐ ξ ∂P n, IsLocallyFiniteMeasure ξ) (hq : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hc : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y)
    (hd : ∀ n, ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (P n) id s (volume.restrict s) z (rateField v) (repulsion v))
    (hm : ∀ K : Set (Space d), IsCompact K → ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ K)^4 ∂P n) ≤ M)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q)))
    {s : Set (Space d)} (hs : MeasurableSet s) (hsb : Bornology.IsBounded s) :
    ∀ H : Measure (Space d) → ℝ≥0∞, Measurable H →
      (∫⁻ ξ, ξ s * H ξ ∂Q) = ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂Q := by
  obtain ⟨r,hr'⟩ := hsb.subset_closedBall (0 : Space d)
  have hvol : volume s ≠ ∞ := ne_top_of_le_ne_top (isCompact_closedBall (0 : Space d) r).measure_lt_top.ne
    (measure_mono hr')
  apply extend_insertion_tests Q hq hs hvol hz hv
  rintro H hh ht ⟨C,hC,hb⟩
  have hlim (D : Set (Space d)) (hD : MeasurableSet D) (hbd : Bornology.IsBounded D)
      (hfin : volume D ≠ ∞) :
      Tendsto (fun n => ∫⁻ ξ, ξ D * H ξ ∂P n) atTop
        (𝓝 (∫⁻ a in D, ∫⁻ ξ, proposal z v H a ξ ∂Q)) := by
    exact (proposal_limit P Q hl hw hz hv hc hn hfin hh ht hC hb).congr'
      (Eventually.of_forall fun n => (dlr_insertion (hl n) hD hv hr (hd n D hD hbd) hh).symm)
  haveI : IsLocallyFiniteMeasure (proposalSpatial Q z v H) := proposalSpatial_local Q hz v hC hb
  suffices he : countSpatial Q H = proposalSpatial Q z v H by
    rw [← countSpatial_apply Q hh hs,he,proposalSpatial_apply Q z v H hs]
  apply compact_open_identification
  intro K U hk hu hku hU
  obtain ⟨B,hB,hUB⟩ := hU
  obtain ⟨M,hM,hbound⟩ := hm B hB
  have h4 (n : ℕ) : (∫⁻ ξ, (ξ U)^4 ∂P n) ≤ M := by
    refine le_trans ?_ (hbound n)
    exact lintegral_mono fun ξ => pow_le_pow_left' (measure_mono hUB) 4
  rw [countSpatial_apply Q hh hk.measurableSet,countSpatial_apply Q hh hu.measurableSet,
    proposalSpatial_apply Q z v H hk.measurableSet,proposalSpatial_apply Q z v H hu.measurableSet]
  exact weighted_count_comparison P Q hw hh ht hC hb hk hu hku hM h4
    (hlim K hk.measurableSet hk.isBounded hk.measure_lt_top.ne)
    (hlim U hu.measurableSet (hB.isBounded.subset hUB)
      (ne_top_of_le_ne_top hB.measure_lt_top.ne (measure_mono hUB)))

#print axioms dlr_closed_insertion
end Paper2.Selection
end
