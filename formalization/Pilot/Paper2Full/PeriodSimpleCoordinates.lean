import Pilot.Paper2Full.PeriodCountingLaw

/-!
# Recovering coordinate sets from simple Euclidean counting measures

Membership is tested against the mass of a singleton. The construction is
canonical and does not depend on a choice of a list of the particles.
-/

open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

def coordinateAtoms (ξ : Measure (Space d)) : Set (Fin d → ℝ) :=
  {x | ξ {(EuclideanSpace.equiv (Fin d) ℝ).symm x} ≠ 0}

theorem coordinateAtoms_count (S : Set (Space d)) :
    coordinateAtoms (Measure.count.restrict S) = (EuclideanSpace.equiv (Fin d) ℝ).symm ⁻¹' S := by
  ext x
  let y := (EuclideanSpace.equiv (Fin d) ℝ).symm x
  change (Measure.count.restrict S) {y} ≠ 0 ↔ y ∈ S
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : y ∈ S
  · rw [inter_eq_self_of_subset_left (singleton_subset_iff.mpr h)]
    simp [h]
  · have he : {y} ∩ S = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      intro z hz
      have heq : z = y := hz.1
      exact h (heq ▸ show z ∈ S from hz.2)
    simp [he,h]

theorem coordinateAtoms_finite {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ)
    (hs : ∃ S : Set (Space d), ξ = Measure.count.restrict S) :
    ∀ K : Set (Fin d → ℝ), IsCompact K → (coordinateAtoms ξ ∩ K).Finite := by
  obtain ⟨S,rfl⟩ := hs
  let e := EuclideanSpace.equiv (Fin d) ℝ
  intro K hK
  have hc := hK.image e.symm.continuous
  haveI : IsLocallyFiniteMeasure (Measure.count.restrict S) := hl
  have h := hc.measure_lt_top (μ := Measure.count.restrict S)
  rw [Measure.restrict_apply hc.measurableSet,Measure.count_apply_lt_top] at h
  rw [coordinateAtoms_count]
  apply (h.image e).subset
  rintro x ⟨hx,hk⟩
  exact ⟨e.symm x,⟨mem_image_of_mem e.symm hk,hx⟩,e.apply_symm_apply _⟩

theorem coordinateAtoms_recovers {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ)
    (hs : ∃ S : Set (Space d), ξ = Measure.count.restrict S) :
    (coordinateConfig (coordinateAtoms ξ) (coordinateAtoms_finite hl hs)).val = ξ := by
  obtain ⟨S,h⟩ := hs
  let e := EuclideanSpace.equiv (Fin d) ℝ
  change Measure.count.restrict (e ⁻¹' coordinateAtoms ξ) = ξ
  rw [h,coordinateAtoms_count]
  apply congrArg (fun A : Set (Space d) => Measure.count.restrict A)
  ext x
  change e.symm (e x) ∈ S ↔ x ∈ S
  rw [e.symm_apply_apply]

theorem coordinateAtoms_measurable {Z : Ω → Measure (Space d)} (hm : Measurable Z)
    (hl : ∀ z, IsLocallyFiniteMeasure (Z z))
    (hs : ∀ z, ∃ S : Set (Space d), Z z = Measure.count.restrict S) :
    Measurable (fun z => (coordinateConfig (coordinateAtoms (Z z))
      (coordinateAtoms_finite (hl z) (hs z))).val) := by
  have he : (fun z => (coordinateConfig (coordinateAtoms (Z z))
      (coordinateAtoms_finite (hl z) (hs z))).val) = Z :=
    funext fun z => coordinateAtoms_recovers (hl z) (hs z)
  rw [he]
  exact hm

theorem coordinateAtoms_translate {ξ : Measure (Space d)} (x : Fin d → ℝ) (y : Fin d → ℝ) :
    let e := EuclideanSpace.equiv (Fin d) ℝ
    y ∈ coordinateAtoms (ξ.map (fun z => z - e.symm x)) ↔ x + y ∈ coordinateAtoms ξ := by
  intro e
  change ξ.map (fun z => z - e.symm x) {e.symm y} ≠ 0 ↔ ξ {e.symm (x+y)} ≠ 0
  have hm : Measurable (fun z : Space d => z - e.symm x) := measurable_id.sub measurable_const
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : (fun z => z - e.symm x) ⁻¹' {e.symm y} = {e.symm (x+y)} := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,sub_eq_iff_eq_add,map_add,add_comm (e.symm y)]
  rw [he]

#print axioms coordinateAtoms
#print axioms coordinateAtoms_count
#print axioms coordinateAtoms_finite
#print axioms coordinateAtoms_recovers
#print axioms coordinateAtoms_measurable
#print axioms coordinateAtoms_translate
end Paper2.Period
