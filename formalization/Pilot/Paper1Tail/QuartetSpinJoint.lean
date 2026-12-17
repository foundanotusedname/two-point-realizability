import Pilot.Paper1Tail.QuartetSpinInput
import Pilot.Paper1Tail.QuartetLabel

/-! One base matching, two independent request layers, and three switch layers.
The shared matching coordinates are identical pointwise, including on exceptional samples. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Full.AnchorDensity Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 210000
variable {d : ℕ} {H : Type}

abbrev JointMark (d : ℕ) (H : Type) := ((Input d × ℝ) × ℝ) × (ℝ × H × ℝ)
abbrev JointField (d : ℕ) (H : Type) := ((Sample d × (Grid d → ℝ)) × (Grid d → ℝ)) ×
    (Grid d → ℝ) × (Grid d → H) × (Grid d → ℝ)

def readJoint (w : Grid d → JointMark d H) : JointField d H :=
  (((fun x => (w x).1.1.1,fun x => (w x).1.1.2),fun x => (w x).1.2),
    fun x => (w x).2.1,fun x => (w x).2.2.1,fun x => (w x).2.2.2)

def requestView (ω : JointField d H) := ω.1

def switchView (ω : JointField d H) := (ω.1.1.1,ω.2)

def jointMove (a : Grid d) (ω : JointField d H) : JointField d H :=
  (((shift a ω.1.1.1,shift a ω.1.1.2),shift a ω.1.2),
    shift a ω.2.1,shift a ω.2.2.1,shift a ω.2.2.2)

theorem shared_matching (ω : JointField d H) : (requestView ω).1.1 = (switchView ω).1 := rfl

theorem joint_shift (b : Grid d) (w : Grid d → JointMark d H) :
    readJoint (shift b w) = jointMove b (readJoint w) := rfl

theorem joint_agree {w w' : Grid d → JointMark d H} {r : ℕ}
    (ha : ∀ i ∈ box d r, w i = w' i) (x : Grid d) (hx : x ∈ box d r) :
    (readJoint w).1.1.1 x = (readJoint w').1.1.1 x ∧
    (readJoint w).1.1.2 x = (readJoint w').1.1.2 x ∧
    (readJoint w).1.2 x = (readJoint w').1.2 x ∧
    (readJoint w).2.1 x = (readJoint w').2.1 x ∧
    (readJoint w).2.2.1 x = (readJoint w').2.2.1 x ∧
    (readJoint w).2.2.2 x = (readJoint w').2.2.2 x := by simp [readJoint,ha x hx]

variable [MeasurableSpace H] (η : Measure H) [IsProbabilityMeasure η]

abbrev requestLaw (d : ℕ) := ((law d).prod (iid uniformMark (Grid d))).prod (iid uniformMark (Grid d))

abbrev extraLaw (d : ℕ) := (iid uniformMark (Grid d)).prod ((iid η (Grid d)).prod (iid uniformMark (Grid d)))

abbrev jointLaw (d : ℕ) := (requestLaw d).prod (extraLaw η d)

abbrev jointMarkLaw (d : ℕ) := (((labelLaw d).prod uniformMark).prod uniformMark).prod
  (uniformMark.prod (η.prod uniformMark))

theorem request_preserving (d : ℕ) :
    MeasurePreserving requestView (jointLaw η d) (requestLaw d) :=
  ⟨measurable_fst,by
    change (jointLaw η d).map Prod.fst = _
    rw [jointLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩

theorem switch_preserving (d : ℕ) :
    MeasurePreserving switchView (jointLaw η d) ((law d).prod (extraLaw η d)) := by
  have ha : MeasurePreserving Prod.fst (requestLaw d) ((law d).prod (iid uniformMark (Grid d))) :=
    ⟨measurable_fst,by rw [requestLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hb : MeasurePreserving Prod.fst ((law d).prod (iid uniformMark (Grid d))) (law d) :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact (hb.comp ha).prod (MeasurePreserving.id (extraLaw η d))

theorem joint_preserving (d : ℕ) :
    MeasurePreserving readJoint (iid (jointMarkLaw η d) (Grid d)) (jointLaw η d) := by
  have ha := ((split_iid (I:=Grid d) (labelLaw d) uniformMark).prod
    (MeasurePreserving.id (iid uniformMark (Grid d)))).comp
    (split_iid ((labelLaw d).prod uniformMark) uniformMark)
  have hb := ((MeasurePreserving.id (iid uniformMark (Grid d))).prod
    (split_iid (I:=Grid d) η uniformMark)).comp (split_iid uniformMark (η.prod uniformMark))
  exact (ha.prod hb).comp (split_iid (((labelLaw d).prod uniformMark).prod uniformMark)
    (uniformMark.prod (η.prod uniformMark)))

#print axioms shared_matching
#print axioms joint_shift
#print axioms joint_agree
#print axioms request_preserving
#print axioms switch_preserving
#print axioms joint_preserving
end Paper1Tail.QuartetSpin
end
