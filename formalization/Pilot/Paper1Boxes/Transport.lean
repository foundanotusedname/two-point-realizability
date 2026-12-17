import Pilot.Paper1Boxes.Correction
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.ZMod.Basic

/-! Rooting a stationary partition. A missing label denotes a site in the
other part of the partition. Equality of masses follows by translating
between any two specified sites in the same shape. -/
open MeasureTheory Finset
noncomputable section
namespace Paper1.Boxes
variable {Ω W S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

def partMass (μ : Measure Ω) (label : Ω → Option (W × S)) (w : W) (i : S) :=
  μ.real {ω | label ω = some (w,i)}

def Reroot (label : Ω → Option (W × S)) (a : W → S → Disp d)
    (τ : Disp d → Ω → Ω) (μ : Measure Ω) : Prop :=
  ∀ w i l, ∀ᵐ ω ∂μ, label ω = some (w,i) ↔ label (τ (a w l - a w i) ω) = some (w,l)

theorem position_uniform {label : Ω → Option (W × S)} {a : W → S → Disp d}
    {τ : Disp d → Ω → Ω} (ht : ∀ z, MeasurePreserving (τ z) μ μ)
    (hm : ∀ w i, MeasurableSet {ω | label ω = some (w,i)}) (hr : Reroot label a τ μ)
    (w : W) (i l : S) : partMass μ label w i = partMass μ label w l := by
  have he : {ω | label ω = some (w,i)} =ᵐ[μ]
      (τ (a w l - a w i)) ⁻¹' {ω | label ω = some (w,l)} := by
    filter_upwards [hr w i l] with ω h
    exact propext h
  unfold partMass Measure.real
  rw [measure_congr he,(ht _).measure_preimage (hm w l).nullMeasurableSet]

variable [Fintype W] [Fintype S]

def shapeMass (μ : Measure Ω) (label : Ω → Option (W × S)) (w : W) :=
  ∑ i, partMass μ label w i

theorem part_total [IsFiniteMeasure μ] {label : Ω → Option (W × S)}
    (hm : ∀ w i, MeasurableSet {ω | label ω = some (w,i)}) :
    ∑ w, shapeMass μ label w = μ.real {ω | label ω ≠ none} := by
  let E (x : W × S) := {ω | label ω = some x}
  have he : {ω | label ω ≠ none} = ⋃ x ∈ (univ : Finset (W × S)), E x := by
    ext ω
    simp only [E,Set.mem_setOf_eq,Set.mem_iUnion,mem_univ,exists_true_left]
    cases label ω <;> simp
  have hd : (↑(univ : Finset (W × S)) : Set (W × S)).PairwiseDisjoint E := by
    intro i _ j _ hn
    exact Set.disjoint_left.mpr fun ω hi hj => hn (Option.some.inj ((show label ω = some i from hi).symm.trans hj))
  rw [he,measureReal_biUnion_finset hd (fun x _ => hm x.1 x.2),Fintype.sum_prod_type]
  rfl

omit [Fintype W] in
theorem position_formula {label : Ω → Option (W × S)} {a : W → S → Disp d}
    {τ : Disp d → Ω → Ω} (ht : ∀ z, MeasurePreserving (τ z) μ μ)
    (hm : ∀ w i, MeasurableSet {ω | label ω = some (w,i)}) (hr : Reroot label a τ μ)
    (w : W) (i : S) : partMass μ label w i = shapeMass μ label w / (Fintype.card S:ℝ) := by
  haveI : Nonempty S := ⟨i⟩
  have hc : (Fintype.card S:ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hc).mpr
  calc
    _ = ∑ _l : S, partMass μ label w i := by simp [mul_comm]
    _ = _ := sum_congr rfl fun l _ => position_uniform ht hm hr w i l

theorem weighted_position {label : Ω → Option (W × S)} {a : W → S → Disp d}
    {τ : Disp d → Ω → Ω} (ht : ∀ z, MeasurePreserving (τ z) μ μ)
    (hm : ∀ w i, MeasurableSet {ω | label ω = some (w,i)}) (hr : Reroot label a τ μ)
    (g : W → S → ℝ) :
    (∑ w, ∑ i, partMass μ label w i * g w i) =
      ∑ w, shapeMass μ label w * ((∑ i, g w i) / (Fintype.card S:ℝ)) := by
  refine sum_congr rfl fun w _ => ?_
  simp only [position_formula ht hm hr,← mul_sum]
  ring

theorem normalized_shapes [IsFiniteMeasure μ] {label : Ω → Option (W × S)}
    (hm : ∀ w i, MeasurableSet {ω | label ω = some (w,i)})
    (hpos : 0 < μ.real {ω | label ω ≠ none}) :
    ∃ wgt : W → ℝ, (∀ w, 0 ≤ wgt w) ∧ (∑ w, wgt w) = 1 ∧
      ∀ w, shapeMass μ label w = μ.real {ω | label ω ≠ none} * wgt w := by
  refine ⟨fun w => shapeMass μ label w / μ.real {ω | label ω ≠ none},?_,?_,?_⟩
  · intro w
    exact div_nonneg (sum_nonneg (fun i _ => measureReal_nonneg)) hpos.le
  · rw [← sum_div,part_total hm,div_self hpos.ne']
  · intro w
    rw [mul_div_cancel₀ _ hpos.ne']

section Example
variable (q : ℕ) [NeZero q]

def cyclicLabel (i : ZMod q) : Option (Unit × ZMod q) := some ((),i)
def cyclicShift (z : Disp 1) (i : ZMod q) := i + (z 0 : ZMod q)
def cyclicSites (_ : Unit) (i : ZMod q) : Disp 1 := fun _ => (i.val : ℤ)

theorem cyclic_reroot [MeasurableSpace (ZMod q)] (ν : Measure (ZMod q)) :
    Reroot (cyclicLabel q) (cyclicSites q) (cyclicShift q) ν := by
  intro w i l
  filter_upwards with ω
  cases w
  simp only [cyclicLabel,cyclicShift,cyclicSites,Pi.sub_apply,Int.cast_sub,
    Int.cast_natCast,ZMod.natCast_zmod_val,Option.some.injEq,Prod.mk.injEq,true_and]
  constructor
  · intro h
    rw [h]; abel
  · intro h
    calc
      ω = ω + (l-i) - (l-i) := by abel
      _ = i := by rw [h]; abel

open scoped ENNReal
variable [MeasurableSpace (ZMod q)] [MeasurableSingletonClass (ZMod q)]

def cyclicLaw : Measure (ZMod q) :=
  (q:ℝ≥0∞)⁻¹ • Measure.sum (fun i : ZMod q => Measure.dirac i)

omit [MeasurableSingletonClass (ZMod q)] in
theorem cyclic_probability : IsProbabilityMeasure (cyclicLaw q) := by
  constructor
  have hq : (q:ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  rw [cyclicLaw,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ]
  simp only [measure_univ,tsum_fintype,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel hq (ENNReal.natCast_ne_top q)

theorem cyclic_preserving (z : Disp 1) :
    MeasurePreserving (cyclicShift q z) (cyclicLaw q) (cyclicLaw q) := by
  have hme : Measurable (cyclicShift q z) := measurable_of_finite _
  refine ⟨hme,?_⟩
  ext s hs
  rw [Measure.map_apply hme hs]
  rw [cyclicLaw,Measure.smul_apply,Measure.smul_apply,Measure.sum_apply _ (hme hs),
    Measure.sum_apply _ hs,tsum_fintype,tsum_fintype]
  apply congrArg (fun a : ℝ≥0∞ => (q:ℝ≥0∞)⁻¹ • a)
  refine Fintype.sum_equiv (Equiv.addRight (z 0 : ZMod q)) _ _ (fun x => ?_)
  rw [Measure.dirac_apply' _ (hme hs),Measure.dirac_apply' _ hs]
  by_cases h : cyclicShift q z x ∈ s
  · have h1 : x ∈ cyclicShift q z ⁻¹' s := h
    have h2 : Equiv.addRight (z 0 : ZMod q) x ∈ s := h
    simp only [Set.indicator,if_pos h1,if_pos h2,Pi.one_apply]
  · have h1 : x ∉ cyclicShift q z ⁻¹' s := h
    have h2 : Equiv.addRight (z 0 : ZMod q) x ∉ s := h
    simp only [Set.indicator,if_neg h1,if_neg h2]

#print axioms cyclic_probability
#print axioms cyclic_preserving
end Example

#print axioms position_uniform
#print axioms part_total
#print axioms position_formula
#print axioms weighted_position
#print axioms normalized_shapes
#print axioms cyclic_reroot
end Paper1.Boxes
end
