import Mathlib.Probability.Integration

/-! Conditional independence for two independent sources. Each conditional
probability is a measurable function of an independent local parent input. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 280000
variable {ι Ω Γ Y : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
  [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Γ}
  [IsProbabilityMeasure ν]

theorem conditional_independence (F : ι → Ω × Γ → Y) (hF : ∀ i, Measurable (F i))
    (hc : ∀ ω : Ω, iIndepFun (fun i η => F i (ω,η)) ν)
    (hq : ∀ S : ι → Set Y, (∀ i, MeasurableSet (S i)) →
      iIndepFun (fun i ω => ν (Prod.mk ω ⁻¹' (F i ⁻¹' S i))) μ) :
    iIndepFun F (μ.prod ν) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s T ht
  let S := fun i => if i ∈ s then T i else ∅
  have hs (i : ι) : MeasurableSet (S i) := by
    by_cases hi : i ∈ s
    · simpa [S,hi] using ht i hi
    · simp [S,hi]
  let q := fun i (ω : Ω) => ν (Prod.mk ω ⁻¹' (F i ⁻¹' S i))
  have hqm (i : ι) : Measurable (q i) := measurable_measure_prodMk_left (hF i (hs i))
  have hi : MeasurableSet (⋂ i ∈ s, F i ⁻¹' T i) :=
    s.finite_toSet.measurableSet_biInter fun i hi => hF i (ht i hi)
  rw [Measure.prod_apply hi]
  calc
    _ = ∫⁻ ω, ∏ i ∈ s, q i ω ∂μ := by
      apply lintegral_congr
      intro ω
      have he : Prod.mk ω ⁻¹' (⋂ i ∈ s, F i ⁻¹' T i) =
          ⋂ i ∈ s, (fun η => F i (ω,η)) ⁻¹' S i := by
        ext η
        simp only [mem_preimage,mem_iInter]
        exact forall_congr' fun i => forall_congr' fun hi => by simp [S,hi]
      rw [he]
      exact (hc ω).measure_inter_preimage_eq_mul s (sets:=S) (fun i _ => hs i)
    _ = ∏ i ∈ s, ∫⁻ ω, q i ω ∂μ :=
      lintegral_prod_eq_prod_lintegral_of_indepFun s q (hq S hs) hqm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Measure.prod_apply (hF i (ht i hi))]
      simp only [q,S,if_pos hi]

/-- A random environment may be replaced separately in every observation
by a local version if these replacements are independent. -/
theorem independent_sections {X : Type} [MeasurableSpace X]
    (Z : Ω → X) (hz : Measurable Z) (U : ι → Ω → X) (hu : iIndepFun U μ)
    (F : ι → X × Γ → Y) (hf : ∀ i, Measurable (F i))
    (hc : ∀ x : X, iIndepFun (fun i η => F i (x,η)) ν)
    (he : ∀ i, ∀ᵐ ω ∂μ, ∀ η, F i (U i ω,η) = F i (Z ω,η)) :
    iIndepFun (fun i (p : Ω × Γ) => F i (Z p.1,p.2)) (μ.prod ν) := by
  let H := fun i (p : Ω × Γ) => F i (Z p.1,p.2)
  have hm (i : ι) : Measurable (H i) :=
    (hf i).comp ((hz.comp measurable_fst).prodMk measurable_snd)
  refine conditional_independence (μ:=μ) (ν:=ν) H hm (fun ω => hc (Z ω)) ?_
  intro S hS
  let q := fun i (x : X) => ν (Prod.mk x ⁻¹' (F i ⁻¹' S i))
  have hq (i : ι) : Measurable (q i) := measurable_measure_prodMk_left (hf i (hS i))
  refine (hu.comp q hq).congr ?_
  intro i
  filter_upwards [he i] with ω hω
  change ν (Prod.mk (U i ω) ⁻¹' (F i ⁻¹' S i)) = ν (Prod.mk ω ⁻¹' (H i ⁻¹' S i))
  apply congrArg (fun A : Set Γ => ν A)
  ext η
  change F i (U i ω,η) ∈ S i ↔ F i (Z ω,η) ∈ S i
  rw [hω η]

#print axioms independent_sections
#print axioms conditional_independence
end Paper2.Rare.Cox
end
