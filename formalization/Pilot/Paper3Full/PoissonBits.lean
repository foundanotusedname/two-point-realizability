import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! The joint law of a family of events is determined by its finite intersections. -/
open MeasureTheory MeasurableSpace Set
noncomputable section
namespace Paper3.PoissonBits
variable {ι : Type}

def positive (s : Finset ι) : Set (ι → Bool) := {z | ∀ i ∈ s, z i = true}

theorem positive_meas (s : Finset ι) : MeasurableSet (positive s) := by
  rw [show positive s = ⋂ i ∈ s, {z | z i = true} by ext; simp [positive]]
  exact MeasurableSet.biInter s.countable_toSet fun i _ =>
    (show Measurable (fun z : ι → Bool => z i) from measurable_pi_apply i) (measurableSet_singleton true)

theorem positive_pi : IsPiSystem (range (positive (ι:=ι))) := by
  classical
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  refine ⟨s ∪ t,?_⟩
  ext z
  simp [positive,or_imp,forall_and]

theorem positive_gen : (inferInstance : MeasurableSpace (ι → Bool)) =
    generateFrom (range positive) := by
  classical
  apply le_antisymm
  · change (⨆ i : ι, MeasurableSpace.comap (fun z : ι → Bool => z i) inferInstance) ≤ _
    refine iSup_le fun i => Measurable.comap_le ?_
    intro s _
    have ht : MeasurableSet[generateFrom (range positive)] {z : ι → Bool | z i = true} := by
      simpa only [positive,Finset.mem_singleton,forall_eq] using
        (measurableSet_generateFrom (s:=range (positive (ι:=ι))) (mem_range_self ({i} : Finset ι)))
    by_cases h : true ∈ s <;> by_cases k : false ∈ s
    · rw [show s = univ by ext b; cases b <;> simp [h,k], preimage_univ]
      exact @MeasurableSet.univ _ (generateFrom (range positive))
    · rw [show s = {true} by ext b; cases b <;> simp [h,k]]
      exact ht
    · rw [show s = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp [h,k],preimage_compl]
      exact ht.compl
    · rw [show s = ∅ by ext b; cases b <;> simp [h,k],preimage_empty]
      exact @MeasurableSet.empty _ (generateFrom (range positive))
  · apply generateFrom_le
    rintro _ ⟨s,rfl⟩
    exact positive_meas s

theorem same_law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → ι → Bool} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ s, μ (f ⁻¹' positive s) = μ (g ⁻¹' positive s)) : μ.map f = μ.map g := by
  refine ext_of_generate_finite _ positive_gen positive_pi ?_ ?_
  · rintro _ ⟨s,rfl⟩
    rw [Measure.map_apply hf (positive_meas s),Measure.map_apply hg (positive_meas s),h]
  · rw [Measure.map_apply hf MeasurableSet.univ,Measure.map_apply hg MeasurableSet.univ,
      preimage_univ,preimage_univ]

#print axioms positive_meas
#print axioms positive_pi
#print axioms positive_gen
#print axioms same_law
end Paper3.PoissonBits
end
