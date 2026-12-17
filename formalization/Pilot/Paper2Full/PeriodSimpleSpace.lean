import Pilot.Paper2Full.PeriodSimpleVersion
import Pilot.Paper2Full.PeriodTranslationLocal
import Pilot.Paper2Full.RandomIntegral

/-!
# Simple counting measures with the evaluation sigma algebra

The sample space is the subtype of all locally finite simple counting measures.
Its measurable structure is the pullback of the raw evaluation sigma algebra.
Translation is defined at every sample. No common null event indexed by all
translations is needed.
-/
open Set MeasureTheory Paper2.WindowGNZ Paper2.PairProcess Paper3.PoissonMarked
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3100000
variable {d : ℕ}

abbrev SimpleSpace (d : ℕ) := {ξ : Measure (Space d) // IsLocallyFiniteMeasure ξ ∧
  ∃ S : Set (Space d), ξ = Measure.count.restrict S}

def simpleRead (u : SimpleSpace d) := coordinateAtoms u.val

theorem simpleRead_finite (u : SimpleSpace d) : ∀ K : Set (Fin d → ℝ), IsCompact K →
    (simpleRead u ∩ K).Finite := coordinateAtoms_finite u.property.1 u.property.2

theorem simpleRead_val (u : SimpleSpace d) :
    (coordinateConfig (simpleRead u) (simpleRead_finite u)).val = u.val :=
  coordinateAtoms_recovers u.property.1 u.property.2

theorem simpleRead_measurable : Measurable (fun u : SimpleSpace d =>
    (coordinateConfig (simpleRead u) (simpleRead_finite u)).val) := by
  simp only [simpleRead_val]
  exact measurable_subtype_coe

theorem empty_simple_sample (d : ℕ) : ∃ u : SimpleSpace d, u.val = 0 :=
  ⟨⟨0,inferInstance,∅,Measure.restrict_empty.symm⟩,rfl⟩

theorem simple_space_section (P : Measure (Measure (Space d)))
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (hs : ∀ᵐ ξ ∂P, ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S) :
    ∃ Z : Measure (Space d) → SimpleSpace d, Measurable Z ∧ Subtype.val ∘ Z =ᵐ[P] id := by
  obtain ⟨X,hx,hm,he,_,_⟩ := simple_coordinate_version (μ:=P) measurable_id hl hs
  let Z (ξ : Measure (Space d)) : SimpleSpace d :=
    ⟨(coordinateConfig (X ξ) (hx ξ)).val,(coordinateConfig (X ξ) (hx ξ)).property,
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' X ξ,rfl⟩
  have hz : Measurable Z := hm.subtype_mk
  exact ⟨Z,hz,he⟩

theorem simple_space_law (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (hs : ∀ᵐ ξ ∂P, ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S) :
    ∃ B : ProbabilityMeasure (SimpleSpace d), (B : Measure (SimpleSpace d)).map Subtype.val = P := by
  obtain ⟨Z,hz,he⟩ := simple_space_section P hl hs
  refine ⟨⟨P.map Z,isProbabilityMeasure_map hz.aemeasurable⟩,?_⟩
  change (P.map Z).map Subtype.val = P
  rw [Measure.map_map measurable_subtype_coe hz]
  exact (Measure.map_congr he).trans Measure.map_id

theorem simple_space_law_injective {P Q : Measure (SimpleSpace d)}
    (h : P.map Subtype.val = Q.map Subtype.val) : P = Q := by
  ext A hA
  obtain ⟨C,hC,rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtype_coe hC,← Measure.map_apply measurable_subtype_coe hC,h]

theorem translated_count_simple (u : SimpleSpace d) (w : Space d) :
    ∃ S : Set (Space d), u.val.map (fun x => w+x) = Measure.count.restrict S := by
  let f := fun x : Space d => w+x
  let X := (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' simpleRead u
  have hx : X.Countable := locally_countable (euclidean_finite _ (simpleRead_finite u))
  have hm : Measurable f := measurable_const.add measurable_id
  have hi : Function.Injective f := fun _ _ h => add_left_cancel h
  have he : u.val = Measure.count.restrict X := (simpleRead_val u).symm
  refine ⟨f '' X,?_⟩
  rw [he]
  change (Measure.count.restrict X).map f = _
  ext C hC
  rw [Measure.map_apply hm hC,Measure.restrict_apply (hm hC),Measure.restrict_apply hC,
    inter_comm _ X,inter_comm C,Measure.count_apply (hx.measurableSet.inter (hm hC)),
    Measure.count_apply ((hx.image f).measurableSet.inter hC),← image_inter_preimage,hi.encard_image]

def simpleTranslate (w : Space d) (u : SimpleSpace d) : SimpleSpace d :=
  ⟨u.val.map (fun x => w+x),translated_locally_finite u.property.1 w,translated_count_simple u w⟩

theorem simpleTranslate_measurable (d : ℕ) : Measurable (simpleTranslate (d:=d)).uncurry := by
  suffices Measurable (fun p : Space d × SimpleSpace d => p.2.val.map (fun x => p.1+x)) from
    this.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let f (p : Space d × SimpleSpace d) (x : Space d) := A.indicator (fun _ => (1:ℝ≥0∞)) (p.1+x)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hA).comp ((measurable_fst.comp measurable_fst).add measurable_snd)
  obtain ⟨g,hg,he⟩ := measurable_version (Z:=fun p : Space d × SimpleSpace d => p.2.val)
    (measurable_subtype_coe.comp measurable_snd) hf
  have heq : (fun p : Space d × SimpleSpace d => p.2.val.map (fun x => p.1+x) A) = g := by
    funext p
    have ht : Measurable (fun x : Space d => p.1+x) := measurable_const.add measurable_id
    rw [he p p.2.property.1,← lintegral_indicator_one hA,
      lintegral_map (show Measurable (A.indicator (1 : Space d → ℝ≥0∞)) from
        measurable_const.indicator hA) ht]
    rfl
  rw [heq]
  exact hg

def simpleShift (x : Fin d → ℝ) := simpleTranslate (-(EuclideanSpace.equiv (Fin d) ℝ).symm x)

theorem simpleShift_measurable (d : ℕ) : Measurable (simpleShift (d:=d)).uncurry := by
  have h := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  exact (simpleTranslate_measurable d).comp ((h.neg.comp measurable_fst).prodMk measurable_snd)

theorem simpleShift_action (x : Fin d → ℝ) (u : SimpleSpace d) (y : Fin d → ℝ) :
    y ∈ simpleRead (simpleShift x u) ↔ x+y ∈ simpleRead u := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have he : (fun z : Space d => -(e.symm x) + z) = (fun z => z - e.symm x) := by
    funext z
    rw [sub_eq_add_neg,add_comm]
  change y ∈ coordinateAtoms (u.val.map (fun z => -(e.symm x) + z)) ↔ x+y ∈ coordinateAtoms u.val
  rw [he]
  exact coordinateAtoms_translate x y

#print axioms simpleRead_finite
#print axioms simpleRead_val
#print axioms simpleRead_measurable
#print axioms empty_simple_sample
#print axioms simple_space_section
#print axioms simple_space_law
#print axioms simple_space_law_injective
#print axioms translated_count_simple
#print axioms simpleTranslate_measurable
#print axioms simpleShift_measurable
#print axioms simpleShift_action
end Paper2.Period
