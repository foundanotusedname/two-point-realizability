import Pilot.Paper2Full.PeriodOrthogonal

/-!
# Haar probability for all orientations, including reflections

The concrete matrix subtype here is also used in the rigid containment
and the uniform approximation arguments.
-/

open Matrix Set MeasureTheory TopologicalSpace
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1700000
variable {d : Type} [Fintype d] [DecidableEq d]

def orientProduct (Q R : Orientation d) : Orientation d :=
  ⟨Q.val * R.val, by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Q.valᵀ,Q.property,Matrix.one_mul,R.property]⟩

def orientTranspose (Q : Orientation d) : Orientation d :=
  ⟨Q.valᵀ, by rw [transpose_transpose]; exact mul_eq_one_comm.mp Q.property⟩

theorem continuous_orientProduct : Continuous (Function.uncurry (orientProduct (d := d))) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)

theorem continuous_orientTranspose : Continuous (orientTranspose (d := d)) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.matrix_transpose

theorem exists_haar_orientation (d : Type) [Fintype d] [DecidableEq d]
    [MeasurableSpace (Orientation d)] [BorelSpace (Orientation d)] :
    ∃ ν : Measure (Orientation d), IsProbabilityMeasure ν ∧
      ∀ Q, MeasurePreserving (orientProduct Q) ν ν := by
  letI : CompactSpace (Orientation d) := compact_orientations d
  letI : Group (Orientation d) := {
    one := ⟨1,identity_orientation⟩
    mul := orientProduct
    inv := orientTranspose
    mul_assoc := fun x y z => Subtype.ext (Matrix.mul_assoc x.val y.val z.val)
    one_mul := fun x => Subtype.ext (Matrix.one_mul x.val)
    mul_one := fun x => Subtype.ext (Matrix.mul_one x.val)
    inv_mul_cancel := fun x => Subtype.ext x.property }
  letI : IsTopologicalGroup (Orientation d) := {
    continuous_mul := continuous_orientProduct
    continuous_inv := continuous_orientTranspose }
  let K : PositiveCompacts (Orientation d) := ⟨⟨univ,isCompact_univ⟩,by
    change (interior (univ : Set (Orientation d))).Nonempty
    rw [interior_univ]
    exact univ_nonempty⟩
  exact ⟨Measure.haarMeasure K,⟨Measure.haarMeasure_self⟩,
    fun Q => measurePreserving_mul_left (Measure.haarMeasure K) Q⟩

#print axioms orientProduct
#print axioms orientTranspose
#print axioms continuous_orientProduct
#print axioms continuous_orientTranspose
#print axioms exists_haar_orientation

end Paper2.Period
