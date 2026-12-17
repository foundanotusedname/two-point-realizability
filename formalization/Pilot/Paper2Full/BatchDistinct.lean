import Pilot.Paper2Full.BatchVoid
import Pilot.Paper2Full.LocationRatio
import Pilot.Paper3Full.PoissonCounting

/-! A finite Poisson sample with diffuse location law almost surely counts a
finite set, without having discarded any repeated occurrence in its definition. -/
open MeasureTheory Set ProbabilityTheory Paper3.PoissonSample Paper3.PoissonMarked
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem distinct_locations (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), Function.Injective x := by
  have hall : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ i j : Fin n, x i = x j → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun _ _ => hij
    have he := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp ((coord_indep μ n).indepFun hij)
    rw [coord_eval,coord_eval] at he
    let D := {p : E × E | p.1 = p.2}
    have hd : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hz : μ.prod μ D = 0 := by
      rw [Measure.prod_apply hd]
      have ht (x : E) : μ (Prod.mk x ⁻¹' D) = 0 := by
        rw [show Prod.mk x ⁻¹' D = {x} by ext y; simp [D,eq_comm],measure_singleton]
      simp [ht]
    rw [← he,Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hd] at hz
    rw [ae_iff]
    simpa [D,Set.preimage,hij] using hz
  exact hall.mono fun _ hx _ _ => hx _ _

theorem batch_injective (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ] (s : ℝ≥0) :
    ∀ᵐ z ∂law μ s, Function.Injective z.2 := by
  have hm : MeasurableSet {z : Batch E | Function.Injective z.2} := by
    change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (fun x : Fin n → E => (⟨n,x⟩ : Batch E)) inferInstance] {z : Batch E | Function.Injective z.2}
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet {x : Fin n → E | Function.Injective x}
    have ht : {x : Fin n → E | Function.Injective x} =
        ⋂ i : Fin n, ⋂ j : Fin n, {x : Fin n → E | x i = x j → i = j} := by
      ext x
      simp only [mem_setOf_eq,mem_iInter]
      exact ⟨fun h _ _ e => h e,fun h _ _ => h _ _⟩
    rw [ht]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i = j
    · simp [h]
    · have hu : MeasurableSet {x : Fin n → E | x i = x j} :=
        (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
      simpa [h,Set.compl_setOf] using hu.compl
  rw [law,Measure.ae_sum_iff]
  intro n
  apply Measure.ae_smul_measure
  exact (ae_map_iff (include_meas (E:=E) n).aemeasurable hm).mpr (distinct_locations μ n)

theorem batch_finite_simple (μ : Measure E) [IsProbabilityMeasure μ] [NoAtoms μ] (s : ℝ≥0) :
    ∀ᵐ z ∂law μ s, ∃ S : Set E, S.Finite ∧ batchCount z = Measure.count.restrict S := by
  filter_upwards [batch_injective μ s] with z hz
  have hf := finite_range z.2
  have hc : batchCount z (range z.2)ᶜ = 0 :=
    (batchCount_empty z hf.measurableSet.compl).mpr fun i h => h (mem_range_self i)
  have ha : ∀ x, batchCount z {x} = 0 ∨ batchCount z {x} = 1 := by
    intro x
    by_cases hx : x ∈ range z.2
    · obtain ⟨i,rfl⟩ := hx
      right
      rw [batchCount_apply z (measurableSet_singleton _),Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact indicator_of_not_mem (show z.2 j ∉ ({z.2 i} : Set E) from fun h => hj (hz h)) _
      · simp
    · left
      exact (batchCount_empty z (measurableSet_singleton _)).mpr fun i hi => hx ⟨i,hi⟩
  obtain ⟨_,he⟩ := countable_measure_atoms (batchCount z) hf.countable hc ha
  refine ⟨_,hf.subset ?_,he⟩
  exact fun x hx => by_contra fun hn => hx (measure_mono_null (singleton_subset_iff.mpr hn) hc)

#print axioms distinct_locations
#print axioms batch_injective
#print axioms batch_finite_simple
end Paper2.Rare
end
