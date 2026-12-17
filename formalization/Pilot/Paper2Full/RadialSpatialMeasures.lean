import Pilot.Paper2Full.RadialProposalLimit
import Mathlib.MeasureTheory.Measure.Regular

/-! The two spatial measures of the window equation with a fixed
configuration test. Regularity upgrades the two compact-open inequalities
to equality on all Borel windows, even if particles hit the boundary. -/
open MeasureTheory Set Filter Metric Paper3.PoissonMarked Paper2.WindowGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d : ℕ}

def countSpatial (P : Measure (Measure (Space d))) (H : Measure (Space d) → ℝ≥0∞) : Measure (Space d) :=
  P.bind fun ξ => H ξ • ξ

def proposalSpatial (P : Measure (Measure (Space d))) (z : ℝ≥0∞) (v : Space d → ℝ)
    (H : Measure (Space d) → ℝ≥0∞) : Measure (Space d) :=
  volume.withDensity fun a => ∫⁻ ξ, proposal z v H a ξ ∂P

theorem countSpatial_apply (P : Measure (Measure (Space d))) {H : Measure (Space d) → ℝ≥0∞}
    (hh : Measurable H) {s : Set (Space d)} (hs : MeasurableSet s) :
    countSpatial P H s = ∫⁻ ξ, ξ s * H ξ ∂P := by
  have hm : Measurable (fun ξ : Measure (Space d) => H ξ • ξ) := by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    simp only [Measure.smul_apply,smul_eq_mul]
    exact hh.mul (Measure.measurable_coe ht)
  rw [countSpatial,Measure.bind_apply hs hm.aemeasurable]
  apply lintegral_congr
  intro ξ
  rw [Measure.smul_apply,smul_eq_mul,mul_comm]

theorem proposalSpatial_apply (P : Measure (Measure (Space d))) (z : ℝ≥0∞) (v : Space d → ℝ)
    (H : Measure (Space d) → ℝ≥0∞) {s : Set (Space d)} (hs : MeasurableSet s) :
    proposalSpatial P z v H s = ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂P :=
  withDensity_apply _ hs

theorem proposalSpatial_local (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    {z : ℝ≥0∞} (hz : z ≠ ∞) (v : Space d → ℝ) {H : Measure (Space d) → ℝ≥0∞}
    {C : ℝ≥0∞} (hc : C ≠ ∞) (hb : ∀ ξ, H ξ ≤ C) :
    IsLocallyFiniteMeasure (proposalSpatial P z v H) := by
  constructor
  intro a
  refine ⟨ball a 1,ball_mem_nhds _ zero_lt_one,?_⟩
  rw [proposalSpatial_apply P z v H measurableSet_ball]
  refine lt_of_le_of_lt (lintegral_mono (g:=fun _ => z * C) ?_) ?_
  · intro x
    refine (lintegral_mono (proposal_bound z v hb x)).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  · rw [setLIntegral_const]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hz hc) measure_ball_lt_top.ne)

theorem compact_open_le {μ ν : Measure (Space d)} [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν]
    (h : ∀ K U : Set (Space d), IsCompact K → IsOpen U → K ⊆ U →
      (∃ B, IsCompact B ∧ U ⊆ B) → μ K ≤ ν U) : μ ≤ ν := by
  refine Measure.le_iff.mpr ?_
  intro s hs
  apply le_of_not_gt
  intro hlt
  obtain ⟨K,hKs,hK,hlt'⟩ := hs.exists_lt_isCompact hlt
  obtain ⟨U,hsU,hU,hsmall⟩ := s.exists_isOpen_lt_of_lt _ hlt'
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  have hsub : K ⊆ U ∩ ball (0 : Space d) (R+1) :=
    subset_inter (hKs.trans hsU) (hR.trans (closedBall_subset_ball (by linarith)))
  exact not_le_of_gt hsmall ((h _ _ hK (hU.inter isOpen_ball) hsub
    ⟨_,isCompact_closedBall _ _,inter_subset_right.trans ball_subset_closedBall⟩).trans
      (measure_mono inter_subset_left))

theorem compact_open_identification {μ ν : Measure (Space d)} [IsLocallyFiniteMeasure ν]
    (h : ∀ K U : Set (Space d), IsCompact K → IsOpen U → K ⊆ U →
      (∃ B, IsCompact B ∧ U ⊆ B) → μ K ≤ ν U ∧ ν K ≤ μ U) : μ = ν := by
  haveI : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    refine ⟨closedBall x 1,closedBall_mem_nhds x zero_lt_one,?_⟩
    have h' := h (closedBall x 1) (ball x 2) (isCompact_closedBall _ _) isOpen_ball
      (closedBall_subset_ball (by norm_num)) ⟨_,isCompact_closedBall _ _,ball_subset_closedBall⟩
    exact h'.1.trans_lt measure_ball_lt_top
  exact le_antisymm (compact_open_le fun K U hk hu hin hb => (h K U hk hu hin hb).1)
    (compact_open_le fun K U hk hu hin hb => (h K U hk hu hin hb).2)

#print axioms countSpatial_apply
#print axioms proposalSpatial_apply
#print axioms proposalSpatial_local
#print axioms compact_open_le
#print axioms compact_open_identification
end Paper2.Selection
end
