import Pilot.Paper1Closure.L1Limit
import Pilot.Paper1Closure.RationalBoxes

/-! The reverse inclusion in Paper 1, Theorem on real densities and closure. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {φ : ℝ} {C : Grid d → ℝ}

theorem finitary_hyperuniform (h : FinitaryCovariance φ C) : Hyperuniform φ C := by
  obtain ⟨_,hs,hz,A,m,μ,hμ,Y,H,hY,_,hshift,_,_,_,_,hm,hc⟩ := h
  have hy : Measurable (process Y) := measurable_pi_lambda _ (fun i => hY.comp (shift_meas i))
  refine ⟨hs,hz,(iid μ (Grid d)).map (process Y),isProbabilityMeasure_map hy.aemeasurable,
    hshift,?_,?_⟩
  · intro i
    rw [integral_map hy.aemeasurable (read_continuous i).aestronglyMeasurable]
    exact hm i
  · intro i j
    rw [integral_map hy.aemeasurable ((read_continuous i).mul (read_continuous j)).aestronglyMeasurable]
    exact hc i j

theorem reverse_inclusion (h : Approximable φ C) : Hyperuniform φ C := by
  apply closed_hyperuniform h.1
  intro ε hε
  obtain ⟨D,hD,he⟩ := h.2 ε hε
  exact ⟨D,finitary_hyperuniform hD,he⟩

#print axioms finitary_hyperuniform
#print axioms reverse_inclusion
end Paper1.Closure
end
