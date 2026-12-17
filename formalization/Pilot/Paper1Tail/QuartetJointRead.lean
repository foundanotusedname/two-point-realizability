import Pilot.Paper1Tail.QuartetMerge
import Pilot.Paper1Tail.QuartetAllocationRead
import Pilot.Paper1Tail.QuartetJointWindow

/-! Every completion preserving the finite joint window fixes the radius,
the address of the sign and its polarity. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Full.RiskSummability
open Paper1Tail.Request Paper1Tail.Pairing Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
open scoped Classical
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
variable {d K m : ℕ} {i j : Fin d} {A L : ℝ} {P : Grid d → ℝ} {H : Type} {h : H → Grid d} {t : H → ℝ}

theorem in_box_of_norm {x : Grid d} {n : ℕ} (h : ‖x‖ ≤ (n:ℝ)) : x ∈ box d n := by
  apply (box_mem _).mpr
  intro k
  have hk := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)).mp h k
  rw [Int.norm_eq_abs,abs_le] at hk
  exact_mod_cast hk

theorem joint_agreement (hd : 0 < d) (i j : Fin d) (K m : ℕ) {w w' : Grid d → JointMark d H}
    (ha : ∀ a ∈ box d (jointRadius hd i j K m (readJoint w)), w a = w' a) :
    QuartetSwitch.agree (switchView (readJoint w)) (switchView (readJoint w')) 0
      (QuartetSwitch.radius (tiles i j) m (switchView (readJoint w))) ∧
    agrees 0 (scan hd K (starts i j) (readJoint w).1) (readJoint w).1 (readJoint w').1 := by
  constructor
  · intro a hb
    rw [sub_zero] at hb
    obtain ⟨he,_,_,hh⟩ := joint_agree ha a (box_mono (le_max_left _ _) hb)
    exact ⟨he,hh⟩
  · intro a hb
    rw [sub_zero] at hb
    obtain ⟨he,hf,hg,_⟩ := joint_agree ha a (box_mono (le_max_right _ _) (in_box_of_norm hb))
    exact ⟨he,hf,hg⟩

variable [Fintype H] [Nonempty H] [MeasurableSpace H]

theorem joint_certificate (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖) (hm : ∀ k, h k ∈ box d m) (h₀ : ∀ k, h k ≠ 0)
    (h₁ : ∀ k, h k ≠ unitVec i) (h₂ : ∀ k, h k ≠ -unitVec i) (K : ℕ) (A : ℝ) (t : H → ℝ) :
    ∀ᵐ w ∂iid (jointMarkLaw (indexLaw H) d) (Grid d),
      (output i j K A L P m h t (readJoint w) 0).1 ∈ box d (jointRadius hd i j K m (readJoint w)) ∧
      ∀ w', (∀ a ∈ box d (jointRadius hd i j K m (readJoint w)), w a = w' a) →
      jointRadius hd i j K m (readJoint w) = jointRadius hd i j K m (readJoint w') ∧
      output i j K A L P m h t (readJoint w) 0 = output i j K A L P m h t (readJoint w') 0 := by
  have hs := (switch_preserving (indexLaw H) d).comp (joint_preserving (indexLaw H) d)
  filter_upwards [hs.quasiMeasurePreserving.ae (key_certificate hm h₀ h₁ h₂ hd (tiles_box hij) t)] with w hw
  constructor
  · unfold output
    split
    · exact box_mono (le_max_left _ _) hw.1
    · exact box_mono (le_max_right _ _) (in_box_of_norm (by
        simpa only [sub_zero] using allocation_bound hd hij hl hp K A (readJoint w).1 0))
  · intro w' ha
    obtain ⟨hs',hr⟩ := joint_agreement hd i j K m ha
    obtain ⟨h₁',hk,hv⟩ := hw.2 (switchView (readJoint w')) hs'
    obtain ⟨h₂',hloc,halloc⟩ := allocation_fixed (A:=A) hd hij hl hp hr
    have he : free (tiles i j) (readJoint w).1.1.1 0 ↔ free (tiles i j) (readJoint w').1.1.1 0 := by
      rw [← locate_none,← locate_none,hloc]
    refine ⟨congrArg₂ max h₁' h₂',?_⟩
    simp only [output,he]
    split
    · exact Prod.ext hk hv
    · exact halloc

#print axioms in_box_of_norm
#print axioms joint_agreement
#print axioms joint_certificate
end Paper1Tail.Merge
end
