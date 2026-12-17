import Pilot.Paper1Boxes.Reference
import Pilot.Paper1Boxes.OldGroups
import Pilot.Paper1Boxes.RandomFilling

/-! Finite reading of a random filling using the reference in the observed
class. The chosen read offset may depend on the first iid field. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.OldGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Reference
variable {d : ℕ} {A W S : Type} [MeasurableSpace A] [Fintype W] [Fintype S]
  [DecidableEq S] [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]

def draw (a : W → S → Disp d) (r : S) (u : Option (W × S)) (t : Grid d → Finset S) : Bool :=
  match u with
  | none => false
  | some (w,i) => decide (i ∈ t (anchor a r w i))

omit [Fintype W] [Fintype S] [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)] in
theorem draw_some (a : W → S → Disp d) (r i : S) (w : W) (t : Grid d → Finset S) :
    (if draw a r (some (w,i)) t then (1 : ℝ) else 0) = occ i (t (anchor a r w i)) := by
  simp [draw,occ]

theorem eval_read {T : Type} [MeasurableSpace T] (μ : Measure (Grid d → T))
    {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    (f : T → V) (hf : Measurable f) (x : Grid d) : Readable μ (fun w => f (w x)) := by
  refine ⟨fun v => (hf.comp (measurable_pi_apply x)) (measurableSet_singleton v),?_⟩
  exact Filter.Eventually.of_forall fun w => ⟨{x},fun w' he => congrArg f (he x (mem_singleton_self x))⟩

theorem draw_read (a : W → S → Disp d) (r : S) {μ : Measure A} [IsProbabilityMeasure μ]
    {ν : Measure (Finset S)} [IsProbabilityMeasure ν] {B : (Grid d → A) → Option (W × S)}
    (hb : Readable (iid μ (Grid d)) B) :
    Readable (iid (μ.prod ν) (Grid d))
      (fun z => draw a r (B (Prod.fst ∘ z)) (Prod.snd ∘ z)) := by
  have hp : MeasurePreserving Prod.fst (μ.prod ν) μ :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  apply (pull (iid_push hp d) hb).bind (fun u z => draw a r u (Prod.snd ∘ z))
  rintro (_|⟨w,i⟩)
  · exact Readable.const _ false
  · exact (eval_read _ Prod.snd measurable_snd (anchor a r w i)).map (fun X => decide (i ∈ X))

#print axioms draw
#print axioms draw_some
#print axioms eval_read
#print axioms draw_read
end Paper1.Boxes.Reference
end
