import Pilot.Paper3Full.PoissonCode
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Count

/-! Finite unions of basis cells suffice to identify the law of the empty-cell bits.
These bits determine a finite simple counting measure pointwise. -/
open MeasureTheory Set Paper3.PoissonCode Paper3.PoissonBits
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

def voidBits (μ : Measure E) (i : Idx E) : Bool := if μ (cell i) = 0 then true else false

theorem voidBits_meas : Measurable (voidBits (E:=E)) := by
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite ((Measure.measurable_coe (cell_open i).measurableSet)
    (measurableSet_singleton 0)) measurable_const measurable_const

omit [BorelSpace E] in
theorem voidBits_inter {Ω : Type} (X : Ω → Measure E) (s : Finset (Idx E)) :
    (voidBits ∘ X) ⁻¹' positive s = {ω | X ω (⋃ i ∈ s, cell i) = 0} := by
  ext ω
  simp only [mem_preimage,positive,mem_setOf_eq,Function.comp_apply,voidBits,
    measure_biUnion_null_iff s.countable_toSet,Finset.mem_coe]
  simp

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem voidBits_law {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {X : Ω → Measure E} {Y : Ξ → Measure E}
    (hx : Measurable X) (hy : Measurable Y)
    (he : ∀ A, MeasurableSet A → P {ω | X ω A = 0} = Q {z | Y z A = 0}) :
    P.map (voidBits ∘ X) = Q.map (voidBits ∘ Y) := by
  have fx := voidBits_meas.comp hx
  have fy := voidBits_meas.comp hy
  refine ext_of_generate_finite _ positive_gen positive_pi ?_ ?_
  · rintro _ ⟨s,rfl⟩
    rw [Measure.map_apply fx (positive_meas s),Measure.map_apply fy (positive_meas s),
      voidBits_inter,voidBits_inter]
    exact he _ (s.finite_toSet.measurableSet_biUnion fun i _ => (cell_open i).measurableSet)
  · rw [Measure.map_apply fx MeasurableSet.univ,Measure.map_apply fy MeasurableSet.univ,
      preimage_univ,preimage_univ,measure_univ,measure_univ]

theorem voidBits_subset {S T : Set E} (ht : IsClosed T)
    (he : voidBits (Measure.count.restrict S) = voidBits (Measure.count.restrict T)) : S ⊆ T := by
  intro x hx
  by_contra hn
  obtain ⟨i,hi,hs⟩ := cell_basis ht.isOpen_compl (mem_compl hn)
  have hz : Measure.count.restrict T (cell i) = 0 := by
    rw [Measure.restrict_apply (cell_open i).measurableSet,
      show cell i ∩ T = ∅ by ext x; exact iff_of_false (fun h => hs h.1 h.2) (by simp),measure_empty]
  have h := congrFun he i
  simp [voidBits,hz] at h
  have hm : ({x} : Set E) ⊆ cell i ∩ S := singleton_subset_iff.mpr ⟨hi,hx⟩
  rw [Measure.restrict_apply (cell_open i).measurableSet] at h
  have := measure_mono_null hm h
  simp at this

theorem voidBits_determine {μ ν : Measure E}
    (hμ : ∃ S : Set E, S.Finite ∧ μ = Measure.count.restrict S)
    (hν : ∃ T : Set E, T.Finite ∧ ν = Measure.count.restrict T)
    (he : voidBits μ = voidBits ν) : μ = ν := by
  obtain ⟨S,hs,rfl⟩ := hμ
  obtain ⟨T,ht,rfl⟩ := hν
  rw [Set.Subset.antisymm (voidBits_subset ht.isClosed he) (voidBits_subset hs.isClosed he.symm)]

#print axioms voidBits
#print axioms voidBits_meas
#print axioms voidBits_inter
#print axioms voidBits_law
#print axioms voidBits_subset
#print axioms voidBits_determine
end Paper2.Rare
end
