import Pilot.Paper2Full.PeriodHaar
import Pilot.Paper2Full.PeriodOrbit

/-!
# Translations and orientations on the Haar average of a process

On the product space the translation acting on the original sample must
be pulled back through its particular orthogonal matrix. Haar invariance
lifts left multiplication to a measure preserving map of the same space.
-/

open Set MeasureTheory Matrix
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2200000
variable {d Ω : Type} [Fintype d] [DecidableEq d]

def orientedSet (X : Ω → Set (d → ℝ)) (z : Orientation d × Ω) : Set (d → ℝ) :=
  {y | z.1.valᵀ *ᵥ y ∈ X z.2}

theorem orientedSet_finite (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (z : Orientation d × Ω) (C : Set (d → ℝ)) (hc : IsCompact C) :
    (orientedSet X z ∩ C).Finite := by
  have H : Continuous (fun y => z.1.valᵀ *ᵥ y) := continuous_const.matrix_mulVec continuous_id
  have h := hx z.2 _ (hc.image H)
  apply (h.image (fun y => z.1.val *ᵥ y)).subset
  intro y hy
  refine ⟨z.1.valᵀ *ᵥ y,⟨hy.1,_,hy.2,rfl⟩,?_⟩
  change z.1.val *ᵥ (z.1.valᵀ *ᵥ y) = y
  rw [mulVec_mulVec,mul_eq_one_comm.mp z.1.property,one_mulVec]

theorem oriented_observable {k : Type} [Fintype k] (X : Ω → Set (d → ℝ))
    (z : Orientation d × Ω) (f : (k → d → ℝ) → ℝ) :
    observable f (orientedSet X z) = observable (rotated f z.1) (X z.2) := by
  symm
  apply observable_rotated
  intro y
  change z.1.valᵀ *ᵥ (z.1.val *ᵥ y) ∈ X z.2 ↔ y ∈ X z.2
  rw [mulVec_mulVec,z.1.property,one_mulVec]

def orientedShift (T : (d → ℝ) → Ω → Ω) (v : d → ℝ) (z : Orientation d × Ω) :=
  (z.1,T (z.1.valᵀ *ᵥ v) z.2)

theorem oriented_shift_action (X : Ω → Set (d → ℝ)) (T : (d → ℝ) → Ω → Ω)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (v : d → ℝ) (z : Orientation d × Ω) (y : d → ℝ) :
    y ∈ orientedSet X (orientedShift T v z) ↔ (fun i => v i + y i) ∈ orientedSet X z := by
  change z.1.valᵀ *ᵥ y ∈ X (T (z.1.valᵀ *ᵥ v) z.2) ↔ z.1.valᵀ *ᵥ (v + y) ∈ X z.2
  rw [mulVec_add]
  exact ht _ _ _

variable [MeasurableSpace (Orientation d)] [BorelSpace (Orientation d)] [MeasurableSpace Ω]
  {ν : Measure (Orientation d)} {μ : Measure Ω}

theorem orientedShift_measurable {T : (d → ℝ) → Ω → Ω} (hT : Measurable T.uncurry) :
    Measurable (orientedShift T).uncurry := by
  have hm : Continuous (fun p : (d → ℝ) × Orientation d => p.2.valᵀ *ᵥ p.1) :=
    (continuous_subtype_val.comp continuous_snd).matrix_transpose.matrix_mulVec continuous_fst
  have hv : Measurable (fun p : (d → ℝ) × Orientation d × Ω => p.2.1.valᵀ *ᵥ p.1) :=
    hm.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (measurable_fst.comp measurable_snd).prodMk
    (hT.comp (hv.prodMk (measurable_snd.comp measurable_snd)))

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem orientedShift_preserves {T : (d → ℝ) → Ω → Ω} (hT : Measurable T.uncurry)
    (hp : ∀ v, MeasurePreserving (T v) μ μ) (v : d → ℝ) :
    MeasurePreserving (orientedShift T v) (ν.prod μ) (ν.prod μ) := by
  let g := fun Q : Orientation d => T (Q.valᵀ *ᵥ v)
  have h : Measurable g.uncurry := measurable_snd.comp
    ((orientedShift_measurable hT).comp (measurable_const.prodMk measurable_id))
  exact (MeasurePreserving.id ν).skew_product (g := g) h (ae_of_all _ fun Q => (hp _).map_eq)

omit [BorelSpace (Orientation d)] in
theorem oriented_invariant (X : Ω → Set (d → ℝ))
    (hν : ∀ Q, MeasurePreserving (orientProduct Q) ν ν) (Q : Orientation d) :
    ∃ S : Orientation d × Ω → Orientation d × Ω, MeasurePreserving S (ν.prod μ) (ν.prod μ) ∧
      ∀ z y, Q.val *ᵥ y ∈ orientedSet X (S z) ↔ y ∈ orientedSet X z := by
  refine ⟨fun z => (orientProduct Q z.1,z.2),?_,?_⟩
  · exact (hν Q).skew_product (g := fun _ => id) measurable_snd
      (ae_of_all _ fun _ => (MeasurePreserving.id μ).map_eq)
  · intro z y
    change (Q.val * z.1.val)ᵀ *ᵥ (Q.val *ᵥ y) ∈ X z.2 ↔ z.1.valᵀ *ᵥ y ∈ X z.2
    rw [transpose_mul,mulVec_mulVec,Matrix.mul_assoc,Q.property,Matrix.mul_one]

#print axioms orientedSet
#print axioms orientedSet_finite
#print axioms oriented_observable
#print axioms orientedShift
#print axioms oriented_shift_action
#print axioms orientedShift_measurable
#print axioms orientedShift_preserves
#print axioms oriented_invariant

end Paper2.Period
