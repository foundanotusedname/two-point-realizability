import Pilot.Paper1Phase.RankPhaseTransfer
import Pilot.Paper1Closure.RealSigns

/-! Paper 1, full-rank non-mixing kernels at every real density. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1Phase.Spectral (inverseEnergy)
open scoped ENNReal
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1400000
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ}

theorem real_phase (i j : Fin d) (hji : j ≠ i) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hp : 0 < φ) (hq : φ < 1) :
    ∃ C : Grid d → ℝ, Hyperuniform φ C ∧ (Function.support C).Finite ∧
      AddSubgroup.closure (steps C) = ⊤ ∧ 0 < C (axis d i.val) ∧ C (axis d j.val) < 0 ∧
      (∃ s, LineMoments i C s ∧ inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m)) ∧
      ¬ MixingCovariance φ C := by
  obtain ⟨D,hD,hn,ha⟩ := JoinedInput.real_signs hd hp hq
  exact lifted_phase i j hji hm hp hq hD hn ha

#print axioms real_phase
end Paper1.RankPhase
end
