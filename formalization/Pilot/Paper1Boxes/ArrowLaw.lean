import Pilot.Paper1Boxes.AncestorTree
import Pilot.Paper1Boxes.GreedyLaw

/-! A stationary iid fair Boolean field. Changing any fixed collection of
bits preserves the law. In particular one can force arrows on the present
diagonal without changing the ancestral history. -/
open Finset MeasureTheory ProbabilityTheory Paper1Full.Resampling Paper1.Boxes.Greedy
open scoped Classical ENNReal
noncomputable section
namespace Paper1.Boxes.Arrow
set_option maxHeartbeats 1200000
variable {d : ℕ}

def law (d : ℕ) : Measure (Grid d → Bool) :=
  Measure.infinitePi (fun _ : Grid d => fair)

instance law_prob : IsProbabilityMeasure (law d) := by unfold law; infer_instance

theorem translate_preserving (z : Grid d) : MeasurePreserving (translate z) (law d) (law d) := by
  have hm : Measurable (translate z) := measurable_pi_lambda _ (fun y => measurable_pi_apply (z+y))
  refine ⟨hm,?_⟩
  apply Measure.eq_infinitePi (fun _ : Grid d => fair)
  intro s t ht
  have hi : Function.Injective (z+·) := fun _ _ he => add_left_cancel he
  have he : translate z ⁻¹' Set.pi (↑s) t = Set.pi (↑(s.image (z+·))) (fun y => t (y-z)) := by
    ext w
    constructor
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simpa [translate] using h (i:=x) hx
    · intro h x hx
      simpa [translate] using h (i:=z+x) (mem_image_of_mem (z+·) hx)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht),he,law,
    Measure.infinitePi_pi,prod_image hi.injOn]
  · simp
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simp [ht x hx]

def flip (p : Grid d → Bool) (w : Grid d → Bool) := fun x => if p x then !(w x) else w x

theorem fair_flip (b : Bool) (S : Set Bool) :
    fair ((fun c : Bool => if b then !c else c) ⁻¹' S) = fair S := by
  cases b
  · rfl
  · simp only [fair,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply',
      MeasurableSet.of_discrete,Set.indicator,Set.mem_preimage,ite_true,Bool.not_true,Bool.not_false]
    exact congrArg ((2:ℝ≥0∞)⁻¹ • ·) (add_comm _ _)

theorem flip_preserving (p : Grid d → Bool) : MeasurePreserving (flip p) (law d) (law d) := by
  have hm : Measurable (flip p) := by
    apply measurable_pi_lambda
    intro x
    exact (measurable_of_countable (fun b : Bool => if p x then !b else b)).comp (measurable_pi_apply x)
  refine ⟨hm,?_⟩
  apply Measure.eq_infinitePi (fun _ : Grid d => fair)
  intro s t ht
  have he : flip p ⁻¹' Set.pi (↑s) t = Set.pi (↑s)
      (fun y => (fun b : Bool => if p y then !b else b) ⁻¹' t y) := rfl
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht),he,law,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  exact prod_congr rfl (fun y _ => fair_flip (p y) (t y))

theorem level_meas (u v : Grid d) (n : ℕ) (x : Grid d) :
    Measurable (fun w => level u v w n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [level]
    apply Measurable.add
    · exact Measurable.ite ((show Measurable (fun w : Grid d → Bool => w (x-u)) from measurable_pi_apply (x-u)) (measurableSet_singleton true))
        (ih (x-u)) measurable_const
    · exact Measurable.ite ((show Measurable (fun w : Grid d → Bool => w (x-v)) from measurable_pi_apply (x-v)) (measurableSet_singleton false))
        (ih (x-v)) measurable_const

theorem alive_meas (u v x : Grid d) : MeasurableSet {w | alive u v w x} := by
  simp only [alive,Set.setOf_forall]
  exact MeasurableSet.iInter fun n => ((level_meas u v n x) (measurableSet_singleton 0)).compl

def incoming (u v x : Grid d) (b : Bool) := {w | alive u v w x ∧ w x = b}

theorem incoming_meas (u v x : Grid d) (b : Bool) : MeasurableSet (incoming u v x b) :=
  (alive_meas u v x).inter ((show Measurable (fun w : Grid d → Bool => w x) from measurable_pi_apply x) (measurableSet_singleton b))

theorem incoming_const (u v x y : Grid d) (b : Bool) :
    law d (incoming u v x b) = law d (incoming u v y b) := by
  have he : translate (x-y) ⁻¹' incoming u v y b = incoming u v x b := by
    ext w
    simp only [Set.mem_preimage,incoming,Set.mem_setOf_eq,alive_shift]
    simp [translate]
  rw [← he]
  exact (translate_preserving (x-y)).measure_preimage (incoming_meas u v y b).nullMeasurableSet

theorem no_collision (u v x : Grid d) :
    law d (incoming u v (x-u) true ∩ incoming u v (x-v) false) = 0 := by
  let A := incoming u v (x-u) true
  let B := incoming u v (x-v) false
  let D := {w | alive u v w x}
  have hU : A ∪ B = D := by ext w; exact (alive_iff u v w x).symm
  have hd : Disjoint (incoming u v x true) (incoming u v x false) := by
    exact Set.disjoint_left.mpr fun w hw hw' => (by decide : true ≠ false) (hw.2.symm.trans hw'.2)
  have he : incoming u v x true ∪ incoming u v x false = D := by
    ext w
    simp only [incoming,Set.mem_union,Set.mem_setOf_eq,D]
    cases w x <;> simp
  have ht := measure_union_add_inter A (incoming_meas u v (x-v) false) (μ:=law d)
  rw [hU,show law d A = law d (incoming u v x true) from incoming_const _ _ _ _ _,
    show law d B = law d (incoming u v x false) from incoming_const _ _ _ _ _,
    ← measure_union hd (incoming_meas u v x false),he] at ht
  exact (ENNReal.add_right_inj (measure_ne_top (law d) D)).mp (ht.trans (add_zero _).symm)

#print axioms law
#print axioms law_prob
#print axioms translate_preserving
#print axioms flip
#print axioms fair_flip
#print axioms flip_preserving
#print axioms level_meas
#print axioms alive_meas
#print axioms incoming
#print axioms incoming_meas
#print axioms incoming_const
#print axioms no_collision
end Paper1.Boxes.Arrow
end
