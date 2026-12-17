import Pilot.Paper2Full.VagueLaw

/-! A translation takes locally finite measures to locally finite measures. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
variable {d : ℕ}

theorem translated_locally_finite {ξ : Measure (Space d)} (h : IsLocallyFiniteMeasure ξ)
    (w : Space d) : IsLocallyFiniteMeasure (ξ.map (fun z => w + z)) := by
  haveI := h
  constructor
  intro x
  refine ⟨Metric.closedBall x 1,Metric.closedBall_mem_nhds x zero_lt_one,?_⟩
  have he : (fun z => w + z) ⁻¹' Metric.closedBall x 1 = (fun y => -w + y) '' Metric.closedBall x 1 := by
    ext z
    constructor
    · exact fun hz => ⟨w+z,hz,neg_add_cancel_left _ _⟩
    · rintro ⟨y,hy,rfl⟩
      change w + (-w + y) ∈ Metric.closedBall x 1
      rwa [add_neg_cancel_left]
  have hm : Measurable (fun z : Space d => w + z) := measurable_const.add measurable_id
  rw [Measure.map_apply hm Metric.isClosed_closedBall.measurableSet,he]
  have hc : Continuous (fun z : Space d => -w + z) := continuous_const.add continuous_id
  exact ((isCompact_closedBall x 1).image hc).measure_lt_top

#print axioms translated_locally_finite
end Paper2.Period
