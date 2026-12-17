import Pilot.Paper3Full.PoissonCode
import Mathlib.Probability.Independence.Basic

/-! Disjoint Borel regions of a Poisson table. Each region is observed through
its void events on a countable bounded basis. Independence holds for arbitrary
index sets and unbounded regions. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Set
open Paper3.PoissonSweep Paper3.PoissonSample Paper3.PoissonSimple
open Paper3.PoissonVoid Paper3.PoissonBits Paper3.PoissonCode
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 250000
variable {E ι : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable {A B : Set E} {D : ι → Set E}

def mask (A : Set E) (ω : Table E) (i : Idx E) : Bool :=
  if ω ∈ avoid (A ∩ cell i) then true else false

omit [MeasurableSpace E] [BorelSpace E] in
theorem mask_true (A : Set E) (ω : Table E) (i : Idx E) :
    mask A ω i = true ↔ ω ∈ avoid (A ∩ cell i) := by simp [mask]

theorem mask_meas (ha : MeasurableSet A) : Measurable (mask A) := by
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite (avoid_meas (ha.inter (cell_open i).measurableSet))
    measurable_const measurable_const

omit [MeasurableSpace E] [BorelSpace E] in
theorem mask_inter (A : Set E) (s : Finset (Idx E)) :
    mask A ⁻¹' positive s = avoid (A ∩ (⋃ i ∈ s, cell i)) := by
  ext ω
  simp only [mem_preimage,positive,mem_setOf_eq,mask_true,avoid,mem_iUnion,mem_inter_iff]
  constructor
  · rintro h t ⟨ha,i,hi,hit⟩
    exact h i hi t ⟨ha,hit⟩
  · exact fun h i hi t hit => h t ⟨hit.1,i,hi,hit.2⟩

variable [Nonempty E] {ν : Measure E} [SigmaFinite ν]

omit [MetricSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem void_multiply (ν : Measure E) [SigmaFinite ν] (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hfa : ν A < ∞) (hfb : ν B < ∞) (hd : Disjoint A B) :
    processLaw ν (avoid (A ∪ B)) = processLaw ν (avoid A) * processLaw ν (avoid B) := by
  have hu : ν (A ∪ B) < ∞ := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfa,hfb⟩)
  rw [avoid_prob ν (ha.union hb) hu,avoid_prob ν ha hfa,avoid_prob ν hb hfb,
    measureReal_def,measureReal_def,measureReal_def,measure_union hd hb,
    ENNReal.toReal_add hfa.ne hfb.ne,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

omit [MetricSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem void_product (ν : Measure E) [SigmaFinite ν] (s : Finset ι) (U : ι → Set E)
    (hm : ∀ i, MeasurableSet (U i)) (hf : ∀ i, ν (U i) < ∞)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) :
    processLaw ν (⋂ i ∈ s, avoid (U i)) = ∏ i ∈ s, processLaw ν (avoid (U i)) := by
  have he (t : Finset ι) : (⋂ i ∈ t, avoid (U i)) = avoid (⋃ i ∈ t, U i) := by
    ext ω
    simp only [mem_iInter,avoid,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro h r ⟨i,hi,hr⟩
      exact h i hi r hr
    · exact fun h i hi r hr => h r ⟨i,hi,hr⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,← ih,he,he,Finset.set_biUnion_insert]
    apply void_multiply ν (hm i) (s.finite_toSet.measurableSet_biUnion (fun j _ => hm j)) (hf i)
    · exact measure_biUnion_lt_top s.finite_toSet fun j _ => hf j
    · rw [Set.disjoint_left]
      intro x hx hy
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp (hd (show i ≠ j by rintro rfl; contradiction)) hx hxj

variable [ProperSpace E] [IsLocallyFiniteMeasure ν]

omit [Nonempty E] [SigmaFinite ν] in
theorem mask_region (ha : MeasurableSet A) (s : Finset (Idx E)) :
    ∃ U : Set E, U ⊆ A ∧ MeasurableSet U ∧ ν U < ∞ ∧ mask A ⁻¹' positive s = avoid U := by
  have hm : MeasurableSet (⋃ i ∈ s, cell i) :=
    s.finite_toSet.measurableSet_biUnion fun i _ => (cell_open i).measurableSet
  refine ⟨_,inter_subset_left,ha.inter hm,?_,mask_inter A s⟩
  refine (measure_mono inter_subset_right).trans_lt ?_
  apply measure_biUnion_lt_top s.finite_toSet
  intro i _
  exact (measure_mono (subset_closure (s:=cell i))).trans_lt i.2.isCompact_closure.measure_lt_top

theorem masks_independent (ν : Measure E) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    (hD : ∀ i, MeasurableSet (D i)) (hd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    iIndepFun (fun i => mask (D i)) (processLaw ν) := by
  let G := fun i => preimage (mask (D i)) '' range (positive (ι:=Idx E))
  have hpi (i : ι) : IsPiSystem (G i) := by
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ _ ⟨_,⟨t,rfl⟩,rfl⟩ _
    refine ⟨_,⟨s ∪ t,rfl⟩,?_⟩
    ext ω
    simp [positive,or_imp,forall_and]
  have hgen (i : ι) : (inferInstance : MeasurableSpace (Idx E → Bool)).comap (mask (D i)) =
      generateFrom (G i) := by rw [positive_gen,comap_generateFrom]
  rw [iIndepFun_iff_iIndep]
  refine iIndepSets.iIndep (fun i => (mask_meas (hD i)).comap_le) G hpi hgen ?_
  apply (iIndepSets_iff _ _).mpr
  intro s f hs
  have hex (i : ι) : ∃ U : Set E, U ⊆ D i ∧ MeasurableSet U ∧ ν U < ∞ ∧ (i ∈ s → f i = avoid U) := by
    by_cases hi : i ∈ s
    · obtain ⟨_,⟨t,rfl⟩,h⟩ := hs i hi
      obtain ⟨U,h1,h2,h3,h4⟩ := mask_region (ν:=ν) (hD i) t
      exact ⟨U,h1,h2,h3,fun _ => h.symm.trans h4⟩
    · exact ⟨∅,empty_subset _,MeasurableSet.empty,by simp,by simp [hi]⟩
  choose U hsub hm hf he using hex
  have hi : (⋂ i ∈ s, f i) = ⋂ i ∈ s, avoid (U i) := by
    apply iInter_congr
    intro i
    apply iInter_congr
    intro hi
    exact he i hi
  rw [hi,void_product ν s U hm hf (fun i j hij => (hd hij).mono (hsub i) (hsub j))]
  exact Finset.prod_congr rfl fun i h => congrArg (processLaw ν) (he i h).symm

#print axioms mask
#print axioms mask_true
#print axioms mask_meas
#print axioms mask_inter
#print axioms void_multiply
#print axioms void_product
#print axioms mask_region
#print axioms masks_independent
end Paper2.Rare.Cox
end
