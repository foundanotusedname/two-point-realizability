import Mathlib

/-!
# Pulling convergence of laws back along an inducing map

The compact target can have uncountably many coordinates. The closed-set
portmanteau implication uses outer approximation of closed sets and does
not require a distance function on the target.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000
variable {X K : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [HasOuterApproxClosed K]

theorem pullback_law {e : X → K} (he : Topology.IsInducing e)
    (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (h : Tendsto (fun n => (ν n).map he.continuous.measurable.aemeasurable) atTop
      (𝓝 (μ.map he.continuous.measurable.aemeasurable))) : Tendsto ν atTop (𝓝 μ) := by
  have hopen (G : Set X) (hg : IsOpen G) :
      (μ : Measure X) G ≤ atTop.liminf (fun n => (ν n : Measure X) G) := by
    obtain ⟨U,hU,rfl⟩ := he.isOpen_iff.mp hg
    have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hU.isClosed_compl
    have hlim := le_measure_liminf_of_limsup_measure_compl_le hU.measurableSet hclosed
    simpa only [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply he.continuous.measurable hU.measurableSet] using hlim
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  apply BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
  intro f hf
  exact integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure hf hopen

#print axioms pullback_law

end Paper2.Period
