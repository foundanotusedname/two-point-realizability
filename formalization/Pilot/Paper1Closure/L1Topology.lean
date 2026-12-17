import Pilot.Paper1Closure.Reverse
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! The closure in the norm topology of the real sequence space. -/
open Paper1Full.Resampling Paper1.Boxes
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {φ : ℝ}

abbrev SequenceSpace (d : ℕ) := lp (fun _ : Grid d => ℝ) 1

def finitarySet (d : ℕ) (φ : ℝ) : Set (SequenceSpace d) :=
  {C | FinitaryCovariance φ C}

def hyperuniformSet (d : ℕ) (φ : ℝ) : Set (SequenceSpace d) :=
  {C | Hyperuniform φ C}

theorem sequence_mem {D : Grid d → ℝ} (h : Summable D) : Memℓp D 1 := by
  apply (memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)).2
  simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using h.abs

theorem sequence_summable (C : SequenceSpace d) : Summable (fun z => C z) := by
  apply Summable.of_norm
  simpa only [ENNReal.toReal_one,Real.rpow_one] using
    (lp.memℓp C).summable (by simp : 0 < (1 : ENNReal).toReal)

theorem sequence_distance (C D : SequenceSpace d) :
    dist C D = ∑' z, |D z - C z| := by
  rw [dist_comm,dist_eq_norm]
  simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs,lp.coeFn_sub,Pi.sub_apply] using
    lp.norm_rpow_eq_tsum (by simp : 0 < (1 : ENNReal).toReal) (D-C)

theorem mem_closure_finitary (C : SequenceSpace d) :
    C ∈ closure (finitarySet d φ) ↔ Approximable φ C := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h
    refine ⟨sequence_summable C,fun ε hε => ?_⟩
    obtain ⟨D,hD,hlt⟩ := h ε hε
    rw [sequence_distance] at hlt
    exact ⟨D,hD,hlt⟩
  · intro h ε hε
    obtain ⟨D,hD,hlt⟩ := h.2 ε hε
    let E : SequenceSpace d := ⟨D,sequence_mem hD.2.1⟩
    refine ⟨E,hD,?_⟩
    rw [sequence_distance]
    exact hlt

theorem closure_subset_hyperuniform (d : ℕ) (φ : ℝ) :
    closure (finitarySet d φ) ⊆ hyperuniformSet d φ := by
  exact fun C hC => reverse_inclusion ((mem_closure_finitary C).mp hC)

#print axioms SequenceSpace
#print axioms finitarySet
#print axioms hyperuniformSet
#print axioms sequence_mem
#print axioms sequence_summable
#print axioms sequence_distance
#print axioms mem_closure_finitary
#print axioms closure_subset_hyperuniform
end Paper1.Closure
end
