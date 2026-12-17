import Pilot.Paper2Full.PeriodHaarObservable
import Pilot.Paper2Full.PeriodSimpleSpace
import Pilot.Paper2Full.PeriodActualTests
import Pilot.Paper2Full.PeriodMeasurableLaw
import Pilot.Paper2Full.PeriodBorelCount

/-! Identify the rotated sample law with the Haar integral on counting-measure events. -/
open Matrix Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3400000
variable {d : ℕ}

def orientPoint (U : Orientation (Fin d)) (x : Space d) : Space d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (U.val *ᵥ (EuclideanSpace.equiv (Fin d) ℝ x))

theorem orientPoint_continuous (U : Orientation (Fin d)) : Continuous (orientPoint U) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  exact e.symm.continuous.comp (continuous_const.matrix_mulVec e.continuous)

theorem orientPoint_inverse (U : Orientation (Fin d)) (x : Space d) :
    orientPoint (orientTranspose U) (orientPoint U x) = x := by
  simp only [orientPoint,orientTranspose,ContinuousLinearEquiv.apply_symm_apply,
    mulVec_mulVec,U.property,one_mulVec,ContinuousLinearEquiv.symm_apply_apply]

theorem oriented_simple_count (U : Orientation (Fin d)) (u : SimpleSpace d) :
    (coordinateConfig (orientedSet simpleRead (U,u))
      (orientedSet_finite simpleRead simpleRead_finite (U,u))).val = u.val.map (orientPoint U) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let X := e ⁻¹' simpleRead u
  let Y := e ⁻¹' orientedSet simpleRead (U,u)
  have hX : X.Countable := locally_countable (euclidean_finite _ (simpleRead_finite u))
  have hm := (orientPoint_continuous U).measurable
  have hi : Function.Injective (orientPoint U) := Function.LeftInverse.injective (orientPoint_inverse U)
  have he : orientPoint U '' X = Y := by
    ext y
    change y ∈ orientPoint U '' X ↔ U.valᵀ *ᵥ e y ∈ simpleRead u
    constructor
    · rintro ⟨x,hx,rfl⟩
      change U.valᵀ *ᵥ e (e.symm (U.val *ᵥ e x)) ∈ simpleRead u
      rw [e.apply_symm_apply,mulVec_mulVec,U.property,one_mulVec]
      exact hx
    · intro hy
      refine ⟨e.symm (U.valᵀ *ᵥ e y),?_,?_⟩
      · change e (e.symm (U.valᵀ *ᵥ e y)) ∈ simpleRead u
        rwa [e.apply_symm_apply]
      · change e.symm (U.val *ᵥ e (e.symm (U.valᵀ *ᵥ e y))) = y
        rw [e.apply_symm_apply,mulVec_mulVec,mul_eq_one_comm.mp U.property,one_mulVec,e.symm_apply_apply]
  have hu : u.val = Measure.count.restrict X := (simpleRead_val u).symm
  change Measure.count.restrict Y = u.val.map (orientPoint U)
  rw [hu,← he]
  ext C hC
  rw [Measure.map_apply hm hC,Measure.restrict_apply (hm hC),Measure.restrict_apply hC,
    inter_comm _ X,inter_comm C,Measure.count_apply (hX.measurableSet.inter (hm hC)),
    Measure.count_apply ((hX.image (orientPoint U)).measurableSet.inter hC),← image_inter_preimage,
    hi.encard_image]

variable [MeasurableSpace (Orientation (Fin d))] [BorelSpace (Orientation (Fin d))]

theorem oriented_law_apply (ν : Measure (Orientation (Fin d)))
    {B : Measure (SimpleSpace d)} [IsProbabilityMeasure B]
    {P : Measure (Measure (Space d))} (hb : B.map Subtype.val = P)
    {C : Set (Measure (Space d))} (hC : MeasurableSet C) :
    (ν.prod B).map (fun z => (coordinateConfig (orientedSet simpleRead z)
      (orientedSet_finite simpleRead simpleRead_finite z)).val) C =
        ∫⁻ U, P.map (fun ξ => ξ.map (orientPoint U)) C ∂ν := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  let Z := fun z : Orientation (Fin d) × SimpleSpace d => (coordinateConfig (orientedSet simpleRead z)
    (orientedSet_finite simpleRead simpleRead_finite z)).val
  have hm : Measurable Z := measurable_config_val.comp
    (measurable_coordinate_config (orientedSet simpleRead) (orientedSet_finite simpleRead simpleRead_finite)
      (fun _ h s => oriented_test_measurable simpleRead simpleRead_finite
        (measurable_from_counts simpleRead simpleRead_finite simpleRead_measurable).1 h s))
  rw [Measure.map_apply hm hC,Measure.prod_apply (hm hC)]
  apply lintegral_congr
  intro U
  have hU : Measurable (fun ξ : Measure (Space d) => ξ.map (orientPoint U)) :=
    Measure.measurable_map _ (orientPoint_continuous U).measurable
  rw [← hb,Measure.map_map hU measurable_subtype_coe,
    Measure.map_apply (hU.comp measurable_subtype_coe) hC]
  apply congrArg (fun A => B A)
  ext u
  change Z (U,u) ∈ C ↔ u.val.map (orientPoint U) ∈ C
  rw [show Z (U,u) = _ from oriented_simple_count U u]

theorem isotropic_haar_law (ν : Measure (Orientation (Fin d))) [IsProbabilityMeasure ν]
    {B : Measure (SimpleSpace d)} [IsProbabilityMeasure B]
    {P : Measure (Measure (Space d))} (hb : B.map Subtype.val = P)
    (hi : ∀ U : Orientation (Fin d), P.map (fun ξ => ξ.map (orientPoint U)) = P) :
    (ν.prod B).map (fun z => (coordinateConfig (orientedSet simpleRead z)
      (orientedSet_finite simpleRead simpleRead_finite z)).val) = P := by
  ext C hC
  rw [oriented_law_apply ν hb hC]
  simp only [hi,lintegral_const,measure_univ,mul_one]

#print axioms orientPoint_continuous
#print axioms orientPoint_inverse
#print axioms oriented_simple_count
#print axioms oriented_law_apply
#print axioms isotropic_haar_law
end Paper2.Period
