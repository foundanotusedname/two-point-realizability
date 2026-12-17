import Pilot.Paper1Tail.QuartetSpinAction
import Pilot.Paper1Boxes.Averaging

/-! One product mark per site supplies the base sample and the fresh sign field.
The law of the input to the partition is unchanged by adjoining the signs. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1.Boxes
open Paper1.Boxes.Greedy Paper1.Boxes.Mixed
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {Ω A : Type}

abbrev Labels (d : ℕ) (A : Type) := Grid d → A × Bool

def separate (read : (Grid d → A) → Ω) (w : Labels d A) : Ω × Coins d :=
  (read (fun x => (w x).1),fun x => (w x).2)

def site (read : (Grid d → A) → Ω) (key : Ω → Grid d → Grid d) (sign : Ω → Grid d → ℝ)
    (w : Labels d A) : Bool := decide (output key sign (separate read w) 0 = 1)

variable {read : (Grid d → A) → Ω} {move : Grid d → Ω → Ω}
  {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}

theorem real_site (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1) (w : Labels d A) :
    realBit (site read key sign) w = output key sign (separate read w) 0 := by
  rcases output_binary (key:=key) hs (separate read w) 0 with h|h <;> simp [site,realBit,h]

theorem shifted_site (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hr : ∀ b w, read (shift b w) = move b (read w))
    (hk' : ∀ ω b x, key ω (b+x) = b + key (move b ω) x)
    (hs' : ∀ ω b x, sign ω (b+x) = sign (move b ω) x) (w : Labels d A) (b : Grid d) :
    realBit (site read key sign) (shift b w) = output key sign (separate read w) b := by
  rw [real_site hs]
  have he : separate read (shift b w) = (move b (separate read w).1,shift b (separate read w).2) := by
    exact Prod.ext (hr b (fun x => (w x).1)) rfl
  rw [he,output_shift hk' hs',shift,add_zero]

variable [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem split_iid {I B : Type} [MeasurableSpace B]
    (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow A B I)
      (iid (α.prod β) I) ((iid α I).prod (iid β I)) := by
  have hp := Layers.join_law α β I
  exact MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm hp

omit [IsProbabilityMeasure μ] in
theorem separate_preserving (hp : MeasurePreserving read (iid ν (Grid d)) μ) :
    MeasurePreserving (separate read) (iid (ν.prod fair) (Grid d)) (μ.prod (coins d)) :=
  (hp.prod (MeasurePreserving.id (coins d))).comp (split_iid ν fair)

omit [IsProbabilityMeasure μ] in
theorem forget_coins (hp : MeasurePreserving read (iid ν (Grid d)) μ) :
    MeasurePreserving (fun w : Labels d A => (separate read w).1) (iid (ν.prod fair) (Grid d)) μ :=
  (show MeasurePreserving Prod.fst (μ.prod (coins d)) μ from
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩).comp (separate_preserving hp)

omit [IsProbabilityMeasure μ] in
theorem site_meas (hp : MeasurePreserving read (iid ν (Grid d)) μ)
    (hk : Measurable key) (hm : Measurable sign) : Measurable (site read key sign) := by
  have hf : Measurable (fun w => output key sign (separate read w) 0) :=
    (measurable_pi_apply _).comp ((output_meas hk hm).comp (separate_preserving hp).measurable)
  apply measurable_to_countable'
  intro b
  change MeasurableSet {w | site read key sign w = b}
  cases b
  · simpa only [site,decide_eq_false_iff_not,Set.compl_setOf] using
      (show MeasurableSet {w | output key sign (separate read w) 0 = 1} from
        hf (measurableSet_singleton _)).compl
  · simpa only [site,decide_eq_true_eq] using
      (show MeasurableSet {w | output key sign (separate read w) 0 = 1} from
        hf (measurableSet_singleton _))

#print axioms real_site
#print axioms shifted_site
#print axioms split_iid
#print axioms separate_preserving
#print axioms forget_coins
#print axioms site_meas
end Paper1Tail.QuartetSpin
end
