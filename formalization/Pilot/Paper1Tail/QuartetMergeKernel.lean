import Pilot.Paper1Tail.QuartetMergeIntegral
import Pilot.Paper1Tail.QuartetSwitchBaseline

/-! The signed-pair integral of this very partition equals the desired
covariance after switching, including all long-range cancellations. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 270000
variable {d K m : ℕ} {i j : Fin d} {A L : ℝ} {H : Type} {h : H → Grid d}

theorem paid_integral (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) (extraPair i j A L) t) =
      targetRate A L (unitVec i) (extraPair i j A L) t) (ρ : ℝ) {u : Grid d} (hu : u ≠ 0) :
    (∫ w in active i j, reservedPair i j K A L (extraPair i j A L) u w ∂source d) =
      (law d).real (edge (tiles i j) 0 u) - (paid i j K A L ρ u + paid i j K A L ρ (-u)) :=
  (reserved_intensity hd hij hl (P:=extraPair i j A L) (correction_far _ _ _ _) K A u).unique
    (root_coeff hd hij hl hA ht ρ hu)

variable [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]

theorem merged_kernel (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) (extraPair i j A L) t) =
      targetRate A L (unitVec i) (extraPair i j A L) t) (ρ : ℝ)
    (hm : ∀ k, h k ∈ box d m) (h₀ : ∀ k, h k ≠ 0)
    (h₁ : ∀ k, h k ≠ unitVec i) (h₂ : ∀ k, h k ≠ -unitVec i)
    (t : H → ℝ) (u : Grid d) (hu : u ≠ 0) :
    (∫ w, mergedPair i j K A L (extraPair i j A L) m h t u w ∂jointLaw (indexLaw H) d) / 4 =
      kernel (tiles i j) i m h t (baseline i j K A L ρ) u := by
  have hp : ∀ z, extraPair i j A L z ≠ 0 → L ≤ ‖z‖ := correction_far _ _ _ _
  rw [merged_integral hd hij hl hp hm h₀ h₁ h₂ K A t hu,paid_integral hd hij hl hA ht ρ hu,
    kernel_integral hm h₀ h₁ h₂ _ _ hu (switch_preserving (indexLaw H) d),baseline_off hu]
  ring

#print axioms paid_integral
#print axioms merged_kernel
end Paper1Tail.Merge
end
