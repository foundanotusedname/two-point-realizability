import Pilot.Paper1Phase.RankPhaseReal
import Pilot.Paper1Phase.RankPhaseFactor

/-! The first two coordinates are selected canonically from the dimension
hypothesis alone. This gives a witness at every real density and every m. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1Phase.Spectral (inverseEnergy)
open scoped ENNReal
noncomputable section
namespace Paper1.RankPhase
variable {d m : ℕ} {φ : ℝ}

theorem every_density (hd : 2 ≤ d) (hm : 2 ≤ m) (hp : 0 < φ) (hq : φ < 1) :
    let i : Fin d := ⟨0,by omega⟩
    ∃ C : Grid d → ℝ, Hyperuniform φ C ∧ (Function.support C).Finite ∧
      AddSubgroup.closure (steps C) = ⊤ ∧ 0 < C (axis d 0) ∧ C (axis d 1) < 0 ∧
      (∃ s, LineMoments i C s ∧ inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m)) ∧
      ¬ MixingCovariance φ C ∧ ¬ FinitaryCovariance φ C := by
  intro i
  let j : Fin d := ⟨1,by omega⟩
  have hj : j ≠ i := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  obtain ⟨C,hu,hf,hgen,hpos,hneg,hs,hbad⟩ := real_phase i j hj hd hm hp hq
  exact ⟨C,hu,hf,hgen,hpos,hneg,hs,hbad,fun h => hbad (finitary_mixing h)⟩

#print axioms every_density
end Paper1.RankPhase
end
