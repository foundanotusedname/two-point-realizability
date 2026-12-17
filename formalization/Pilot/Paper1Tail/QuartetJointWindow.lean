import Pilot.Paper1Tail.QuartetSpinJoint
import Pilot.Paper1Tail.QuartetSwitchCertificate
import Pilot.Paper1Tail.QuartetWindow
import Pilot.Paper1Tail.QuartetSquare

/-! Simultaneous control of the initial matching, local rewiring and four
candidate request windows, sharing the same reservation data. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Request Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.QuartetSwitch Paper1Tail.Square
noncomputable section
namespace Paper1Tail.Merge
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000
variable {d K m : ℕ} {i j : Fin d} {H : Type}

def starts (i j : Fin d) (p : Bool × Bool) := (0 : Grid d) - offset i j p

def jointRadius (hd : 0 < d) (i j : Fin d) (K m : ℕ) (ω : JointField d H) :=
  max (QuartetSwitch.radius (tiles i j) m (switchView ω)) (scan hd K (starts i j) ω.1)

variable [Fintype H] [Nonempty H] [MeasurableSpace H]

omit [Fintype H] [Nonempty H] in
theorem jointRadius_meas (hd : 0 < d) (i j : Fin d) (K m : ℕ) :
    Measurable (jointRadius (H:=H) hd i j K m) := by
  have hs : Measurable (switchView (d:=d) (H:=H)) :=
    ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd
  exact ((QuartetSwitch.radius_measurable _ _).comp hs).max ((scan_meas hd K (starts i j)).comp measurable_fst)

theorem jointRadius_tail (hd : 0 < d) (i j : Fin d) (K m : ℕ) (H : Type) [Fintype H] [Nonempty H]
    [MeasurableSpace H] {s : ℝ} (hs : 0 ≤ s) :
    (jointLaw (indexLaw H) d).real {ω | s < (jointRadius hd i j K m ω : ℝ)} ≤
      ((45+6*((m:ℝ)+1))^d + 4*((K:ℝ)+1)*40^d)/(1+s)^d := by
  haveI : IsProbabilityMeasure (requestLaw d) := by infer_instance
  haveI : IsProbabilityMeasure (extraLaw (indexLaw H) d) := by infer_instance
  haveI : IsProbabilityMeasure (jointLaw (indexLaw H) d) := by infer_instance
  let E := {ω : SwitchField d H | s < (QuartetSwitch.radius (tiles i j) m ω : ℝ)}
  let F := {ω : Fields d | s < (scan hd K (starts i j) ω : ℝ)}
  have he : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (QuartetSwitch.radius_measurable _ _))
  have hf : MeasurableSet F := measurableSet_lt measurable_const
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (scan_meas hd K (starts i j)))
  have hu : {ω : JointField d H | s < (jointRadius hd i j K m ω : ℝ)} =
      switchView ⁻¹' E ∪ requestView ⁻¹' F := by
    ext ω
    simp only [E,F,Set.mem_setOf_eq,Set.mem_union,Set.mem_preimage,jointRadius,Nat.cast_max,
      lt_max_iff,requestView]
  rw [hu,add_div]
  refine (measureReal_union_le _ _).trans ?_
  rw [(switch_preserving (indexLaw H) d).measureReal_preimage he.nullMeasurableSet,
    (request_preserving (indexLaw H) d).measureReal_preimage hf.nullMeasurableSet]
  exact add_le_add (QuartetSwitch.radius_tail (H:=H) (tiles i j) m hs) (scan_tail hd K (starts i j) hs)

#print axioms jointRadius_meas
#print axioms jointRadius_tail
end Paper1Tail.Merge
end
