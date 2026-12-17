import Pilot.Paper2Full.RadialWeakCompact
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn

/-! An upper bound on probabilities of an open exceptional set is
preserved by the same subsequence for every closed constraint. -/
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1700000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem law_closed_control (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)] :
    ∃ (Q : Measure X) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      (∀ f : X → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x ∂P (ψ n)) atTop
        (𝓝 (∫ x, f x ∂Q))) ∧
      ∀ (K : Set X) (ε : ℝ≥0∞), IsClosed K → (∀ n, P n Kᶜ ≤ ε) → Q Kᶜ ≤ ε := by
  obtain ⟨Q,ψ,hQ,hψ,hlim⟩ := compact_law_subsequence P
  refine ⟨Q,ψ,hQ,hψ,hlim,?_⟩
  intro K ε hk he
  letI := TopologicalSpace.metrizableSpaceMetric X
  let R : ℕ → ProbabilityMeasure X := fun n => ⟨P (ψ n),inferInstance⟩
  let S : ProbabilityMeasure X := ⟨Q,hQ⟩
  have ht : Tendsto R atTop (𝓝 S) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => hlim f f.continuous
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hk.isOpen_compl).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  exact hn.trans (he (ψ n))

#print axioms law_closed_control
end Paper2.Selection
end
