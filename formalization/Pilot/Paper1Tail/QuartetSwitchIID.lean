import Pilot.Paper1Tail.QuartetSwitchCertificate
import Pilot.Paper1Boxes.IndependentLayers

/-! A single iid input field supplies the original matching algorithm,
minimum priorities, uniform displacement labels, and independent coins. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing Paper1.Boxes.Layers
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {H : Type} [Fintype H] [Nonempty H] [MeasurableSpace H]
set_option maxHeartbeats 2100000

abbrev Mark (d : ℕ) (H : Type) := Input d × ℝ × H × ℝ
abbrev markLaw (d : ℕ) (H : Type) [Fintype H] [Nonempty H] [MeasurableSpace H] :=
  (labelLaw d).prod (uniformMark.prod ((indexLaw H).prod uniformMark))

def unpack (w : Grid d → Mark d H) : SwitchField d H :=
  (fun x => (w x).1,fun x => (w x).2.1,fun x => (w x).2.2.1,fun x => (w x).2.2.2)

theorem split_law {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : I → A × B => ((fun i => (w i).1),fun i => (w i).2))
      (iid (μ.prod ν) I) ((iid μ I).prod (iid ν I)) := by
  refine ⟨(measurable_pi_lambda _ (fun i => (measurable_pi_apply i).fst)).prodMk
    (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).snd)),?_⟩
  rw [← (join_law μ ν I).map_eq,Measure.map_map (by fun_prop) join_meas]
  exact Measure.map_id

theorem unpack_law (d : ℕ) (H : Type) [Fintype H] [Nonempty H] [MeasurableSpace H] :
    MeasurePreserving unpack (iid (markLaw d H) (Grid d)) (switchLaw d H) := by
  have ha := split_law (I:=Grid d) (indexLaw H) uniformMark
  have hb := ((MeasurePreserving.id (iid uniformMark (Grid d))).prod ha).comp
    (split_law uniformMark ((indexLaw H).prod uniformMark))
  exact ((MeasurePreserving.id (law d)).prod hb).comp
    (split_law (labelLaw d) (uniformMark.prod ((indexLaw H).prod uniformMark)))

omit [Fintype H] [Nonempty H] [MeasurableSpace H] in
theorem unpack_shift (a : Grid d) (w : Grid d → Mark d H) :
    unpack (shift a w) = translate a (unpack w) := rfl

omit [Fintype H] [Nonempty H] [MeasurableSpace H] in
theorem unpack_agree {w w' : Grid d → Mark d H} {r : ℕ} (ha : ∀ i ∈ box d r, w i = w' i) :
    agree (unpack w) (unpack w') 0 r := by
  intro i hi
  rw [sub_zero] at hi
  simp [unpack,ha i hi]

#print axioms Mark
#print axioms markLaw
#print axioms unpack
#print axioms split_law
#print axioms unpack_law
#print axioms unpack_shift
#print axioms unpack_agree
end Paper1Tail.QuartetSwitch
end
