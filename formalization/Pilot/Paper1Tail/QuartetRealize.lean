import Pilot.Paper1Tail.QuartetMergeBalance
import Pilot.Paper1Tail.QuartetJointRead
import Pilot.Paper1Tail.QuartetTailRealization
import Pilot.Paper1Tail.QuartetMergeKernel
import Pilot.Paper1Tail.QuartetSwitchSilent

/-! The switch family is realized by measurable factors of iid labels,
with one joint stopping radius and the critical tail bound. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 5200
variable {d K m : ℕ} {i j : Fin d} {A L : ℝ} {H : Type} {h : H → Grid d}
variable [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]

theorem realize_switch (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L) (hA : 0 ≤ A)
    (ht : ∀ t, (source d).real (chosen K A L (unitVec i) (extraPair i j A L) t) =
      targetRate A L (unitVec i) (extraPair i j A L) t) (ρ : ℝ)
    (hm : ∀ k, h k ∈ box d m) (h₀ : ∀ k, h k ≠ 0)
    (h₁ : ∀ k, h k ≠ unitVec i) (h₂ : ∀ k, h k ≠ -unitVec i)
    (t : H → ℝ) (hf : (Function.support (kernel (tiles i j) i m h t (baseline i j K A L ρ))).Finite) :
    CriticalFactor (1/2) (kernel (tiles i j) i m h t (baseline i j K A L ρ)) := by
  haveI : IsProbabilityMeasure (requestLaw d) := by infer_instance
  haveI : IsProbabilityMeasure (extraLaw (indexLaw H) d) := by infer_instance
  haveI : IsProbabilityMeasure (jointLaw (indexLaw H) d) := by infer_instance
  haveI : IsProbabilityMeasure (jointMarkLaw (indexLaw H) d) := by infer_instance
  let P := extraPair i j A L
  have hp : ∀ z, P z ≠ 0 → L ≤ ‖z‖ := correction_far _ _ _ _
  have hm' := output_meas hd hij hl hp hm h₀ h₁ h₂ K A t
  have hs := output_shift hd hij hl hp hm h₀ h₁ h₂ K A t
  refine realize_from_partition (key:=fun w x => (output i j K A L P m h t w x).1)
    (sign:=fun w x => (output i j K A L P m h t w x).2) (move:=jointMove)
    (r:=jointRadius hd i j K m) (c:=(45+6*((m:ℝ)+1))^d + 4*((K:ℝ)+1)*40^d)
    (joint_preserving (indexLaw H) d) (measurable_pi_lambda _ fun x => (hm' x).fst)
    (measurable_pi_lambda _ fun x => (hm' x).snd) (output_sign i j K A L P m h t) joint_shift
    (fun w b x => congrArg Prod.fst (hs w b x)) (fun w b x => by
      have e := congrArg Prod.snd (hs w b x)
      exact e)
    ?_ (jointRadius_meas hd i j K m) ?_ (by positivity)
    (fun _ => jointRadius_tail hd i j K m H) hf ?_ (merged_kernel hd hij hl hA ht ρ hm h₀ h₁ h₂ t)
  · filter_upwards [joint_certificate hd hij hl hp hm h₀ h₁ h₂ K A t] with w hw
    refine ⟨hw.1,fun w' hw' => ?_⟩
    obtain ⟨hr,he⟩ := hw.2 w' hw'
    exact ⟨hr,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · filter_upwards [output_balance hd hij hl hp hm h₀ h₁ h₂ K A t] with w hw
    exact hw 0
  · rw [kernel_origin _ _ _ _ _ h₀,baseline_zero]

#print axioms realize_switch
end Paper1Tail.Merge
end
