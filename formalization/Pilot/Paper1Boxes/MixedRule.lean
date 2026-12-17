import Pilot.Paper1Boxes.OutputRule
import Pilot.Paper1Boxes.IndependentLayers
import Pilot.Paper1Boxes.ReferenceMoment

/-! A single input at each site supplies the geometric labels and two
independent random subsets. Selection of one filling is local once the
labels and the reference position have been read. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes.Reference Paper1.Boxes.OldGroups Paper1.Boxes.RandomFilling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Mixed
set_option maxHeartbeats 1600000
variable {d : ℕ} {A W S V T : Type} [MeasurableSpace A]
  [Fintype W] [Fintype V] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]
  [MeasurableSpace (Finset T)] [MeasurableSingletonClass (Finset T)]
  {μ : Measure A} [IsProbabilityMeasure μ]
  {ν : Measure (Finset S)} [IsProbabilityMeasure ν]
  {η : Measure (Finset T)} [IsProbabilityMeasure η]

abbrev Mark (A S T : Type) := A × (Finset S × Finset T)

def chooseBit (a : W → S → Disp d) (b : V → T → Disp d) (r : S) (s : T)
    (u : Option (W × S)) (v : Option (V × T))
    (x : Grid d → Finset S) (y : Grid d → Finset T) :=
  match u with
  | none => draw b s v y
  | some wi => draw a r (some wi) x

def output (a : W → S → Disp d) (b : V → T → Disp d) (r : S) (s : T)
    (B : (Grid d → A) → Option (W × S)) (E : (Grid d → A) → Option (V × T))
    (z : Grid d → Mark A S T) :=
  chooseBit a b r s (B (Prod.fst ∘ z)) (E (Prod.fst ∘ z))
    (fun i => (z i).2.1) (fun i => (z i).2.2)

theorem read_output (a : W → S → Disp d) (b : V → T → Disp d) (r : S) (s : T)
    {B : (Grid d → A) → Option (W × S)} {E : (Grid d → A) → Option (V × T)}
    (hb : Readable (iid μ (Grid d)) B) (he : Readable (iid μ (Grid d)) E) :
    Readable (iid (μ.prod (ν.prod η)) (Grid d)) (output a b r s B E) := by
  have hp : MeasurePreserving Prod.fst (μ.prod (ν.prod η)) μ :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  apply (pull (iid_push hp d) hb).bind (fun u z => chooseBit a b r s u (E (Prod.fst ∘ z))
    (fun i => (z i).2.1) (fun i => (z i).2.2))
  rintro (_|⟨w,i⟩)
  · apply (pull (iid_push hp d) he).bind (fun v z => draw b s v (fun j => (z j).2.2))
    rintro (_|⟨v,j⟩)
    · exact Readable.const _ false
    · exact (eval_read _ (fun z : Mark A S T => z.2.2) (measurable_snd.comp measurable_snd)
        (anchor b s v j)).map (fun X => decide (j ∈ X))
  · exact (eval_read _ (fun z : Mark A S T => z.2.1) (measurable_fst.comp measurable_snd)
      (anchor a r w i)).map (fun X => decide (i ∈ X))

def value (a : W → S → Disp d) (b : V → T → Disp d) (r : S) (s : T)
    (u : Option (W × S)) (v : Option (V × T))
    (x : Grid d → Finset S) (y : Grid d → Finset T) : ℝ :=
  if chooseBit a b r s u v x y then 1 else 0

omit [Fintype W] [Fintype S] [Fintype V] [Fintype T]
    [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]
    [MeasurableSpace (Finset T)] [MeasurableSingletonClass (Finset T)] in
theorem value_left (a : W → S → Disp d) (b : V → T → Disp d) (r : S) (s : T)
    (w : W) (i : S) (v : Option (V × T)) (x : Grid d → Finset S) (y : Grid d → Finset T) :
    value a b r s (some (w,i)) v x y = occ i (x (anchor a r w i)) := draw_some a r i w x

omit [Fintype W] [Fintype S] [Fintype V] [Fintype T]
    [MeasurableSpace (Finset S)] [MeasurableSingletonClass (Finset S)]
    [MeasurableSpace (Finset T)] [MeasurableSingletonClass (Finset T)] in
theorem value_right (a : W → S → Disp d) (b : V → T → Disp d) (r : S) (s : T)
    (v : V) (j : T) (x : Grid d → Finset S) (y : Grid d → Finset T) :
    value a b r s none (some (v,j)) x y = occ j (y (anchor b s v j)) := draw_some b s j v y

def pack (z : Grid d → A) (x : Grid d → Finset S) (y : Grid d → Finset T) :
    Grid d → Mark A S T := fun i => (z i,x i,y i)

omit [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [MeasurableSingletonClass (Finset S)] [MeasurableSingletonClass (Finset T)] in
theorem unpack (F : (Grid d → Mark A S T) → ℝ) (hF : Measurable F)
    (hb : ∀ z, |F z| ≤ 1) :
    (∫ z, F z ∂iid (μ.prod (ν.prod η)) (Grid d)) =
      ∫ z, ∫ x, ∫ y, F (pack z x y) ∂iid η (Grid d) ∂iid ν (Grid d) ∂iid μ (Grid d) := by
  rw [Layers.integrate μ (ν.prod η) F hF ((integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hb z)))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  have hm : Measurable (fun t : Grid d → Finset S × Finset T => F (Layers.join (z,t))) :=
    hF.comp (Layers.join_meas.comp (measurable_const.prodMk measurable_id))
  exact Layers.integrate ν η _ hm ((integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by simpa [Real.norm_eq_abs] using hb (Layers.join (z,t)))))

#print axioms chooseBit
#print axioms output
#print axioms read_output
#print axioms value
#print axioms value_left
#print axioms value_right
#print axioms pack
#print axioms unpack
end Paper1.Boxes.Mixed
end
