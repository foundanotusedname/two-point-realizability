import Pilot.Paper1Phase.RankPhaseSigns
import Pilot.Paper1Phase.RankPhaseProduct
import Pilot.Paper1Phase.RankPhaseObstruction
import Pilot.Paper1Phase.RankPhaseEnergy

/-! Paper 1, full-rank non-mixing kernels at every real density. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1Phase.Spectral (inverseEnergy)
open scoped ENNReal
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1400000
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ}

theorem lifted_spectrum (i : Fin d) (hm : 0 < m) (hD : FinitaryCovariance φ D)
    (hn : ∀ x, x ≠ 0 → D x ≤ 0) :
    ∃ s, LineMoments i (liftKernel i m D) s ∧
      inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m) := by
  obtain ⟨A,ha,hs,ho⟩ := axis_set i hD
  let g := basePoly i m D A
  let s := fun t => fejer m t * g t
  have hg : Continuous g := base_continuous i m D A
  have hz : ∀ t, 0 ≤ g t := base_nonnegative i m hD hn ha
  refine ⟨s,⟨(fejer_continuous m).mul hg,fun t => mul_nonneg (fejer_nonneg m t) (hz t),?_⟩,?_⟩
  · intro k
    rw [angular_lag,← along_axis]
    exact (product_coefficient i hm hD hs ho k).symm
  · rw [inverse_multiplier (s:=s) hm hg hz (fun _ => rfl),show angular g = _ from base_mean i hm hD ha]

theorem lifted_phase (i j : Fin d) (hji : j ≠ i) (hm : 2 ≤ m)
    (hp : 0 < φ) (hq : φ < 1) (hD : FinitaryCovariance φ D)
    (hn : ∀ x, x ≠ 0 → D x ≤ 0) (ha : ∀ k : Fin d, D (axis d k.val) < 0) :
    ∃ C : Grid d → ℝ, Hyperuniform φ C ∧ (Function.support C).Finite ∧
      AddSubgroup.closure (steps C) = ⊤ ∧ 0 < C (axis d i.val) ∧ C (axis d j.val) < 0 ∧
      (∃ s, LineMoments i C s ∧ inverseEnergy m s = ENNReal.ofReal (φ*(1-φ)/m)) ∧
      ¬ MixingCovariance φ C := by
  have hM : 0 < m := by omega
  obtain ⟨hf,hu⟩ := lift_hyperuniform i hM hD
  obtain ⟨hpos,hneg,hgen⟩ := lifted_signs hji hm hp hq hD hn ha
  obtain ⟨s,hs,he⟩ := lifted_spectrum i hM hD hn
  exact ⟨_,hu,hf,hgen,hpos,hneg,⟨s,hs,he⟩,obstruction i hm hp hq hs he⟩

#print axioms lifted_spectrum
#print axioms lifted_phase
end Paper1.RankPhase
end
