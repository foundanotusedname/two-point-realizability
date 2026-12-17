import Pilot.Paper2Full.VoidTransfer
import Pilot.Paper2Full.BatchDistinct
import Pilot.Paper2Full.RareClusterPoisson
import Pilot.Paper2Full.WindowEntropy

/-! Identification in law of the subgraph construction and ordered sampling on a window. -/
open MeasureTheory Set Paper3.PoissonMarked Paper3.PoissonSimple Paper3.PoissonPartition
open Paper2.PairProcess
open Paper3.PoissonSweep
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 500000
variable {d : ℕ} {l : Space d → ℝ} {A : Set (Space d)}

theorem projected_finite (hd : 0 < d) (hl : Measurable l) (ha : MeasurableSet A)
    (hf : (∫⁻ x in A, ENNReal.ofReal (l x)) < ∞) :
    ∀ᵐ η ∂law d, ∃ S : Set (Space d), S.Finite ∧
      (draw l η).restrict A = Measure.count.restrict S := by
  have hm : Measurable (fun η => draw l η A) := (Measure.measurable_coe ha).comp (fixed_meas hl)
  have ht : ∀ᵐ η ∂law d, draw l η A < ∞ := by
    apply ae_lt_top hm
    simp_rw [subgraph_count hl ha]
    rw [mean_count _ (subgraph_meas hl ha),subgraph_mass hl ha]
    exact hf.ne
  filter_upwards [ht,ae_simple d hd] with η h hη
  obtain ⟨S,hs,he⟩ := draw_simple l hη.1
  rw [he,Measure.restrict_apply ha] at h
  refine ⟨A ∩ S,Measure.count_apply_lt_top.mp h,?_⟩
  rw [he,Measure.restrict_restrict ha]

theorem window_batch (hd : 0 < d) (hl : Measurable l) (ha : MeasurableSet A)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NoAtoms μ] (s : ℝ≥0)
    (hm : ∀ B, MeasurableSet B → (∫⁻ x in B ∩ A, ENNReal.ofReal (l x)) = (s:ℝ≥0∞)*μ B) :
    marginal (law d) (draw l) A = (Paper3.PoissonSample.law μ s).map batchCount := by
  have hf (B : Set (Space d)) (hb : MeasurableSet B) :
      (∫⁻ x in B ∩ A, ENNReal.ofReal (l x)) < ∞ := by
    rw [hm B hb]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ B)
  have hf' : (∫⁻ x in A, ENNReal.ofReal (l x)) < ∞ := by simpa using hf univ MeasurableSet.univ
  apply void_transfer (marginal_meas (fixed_meas hl) ha) batchCount_meas
    (projected_finite hd hl ha hf') (batch_finite_simple μ s)
  intro B hb
  simp_rw [Measure.restrict_apply hb]
  rw [conditional_void hl (hb.inter ha) (hf _ hb),batch_void μ s hb,hm B hb,
    ENNReal.toReal_mul,ENNReal.coe_toReal,measureReal_def]

#print axioms projected_finite
#print axioms window_batch
end Paper2.Rare.Cox
end
