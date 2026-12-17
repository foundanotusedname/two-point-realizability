import Pilot.Paper2Full.PeriodUntruncate
import Pilot.Paper2Full.PeriodBound

/-!
# Removing truncation for the factorial moment on a fixed compact window

The count in the union of the projections of the support controls the
ordered distinct-pair statistic, even for kernels meeting the diagonal.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2100000
variable {Ω d : Type} [Fintype d] [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem pair_expectation_limit (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : Ω → Set (d → ℝ)) (Y : ∀ n, Ξ n → Set (d → ℝ))
    (hy : ∀ n z, ∀ K : Set (d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (h4 : ∀ K : Set (d → ℝ), IsCompact K → ∃ B : ℝ, ∀ n,
      Integrable (fun z => ((Y n z ∩ K).ncard : ℝ)^4) (P n) ∧
      (∫ z, ((Y n z ∩ K).ncard : ℝ)^4 ∂P n) ≤ B)
    {f : (Fin 2 → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hi : Integrable (fun z => observable f (X z)) μ)
    (hj : ∀ n, Integrable (fun z => observable f (Y n z)) (P n))
    (ht : ∀ R : ℝ, 0 < R →
      Tendsto (fun n => ∫ z, truncateValue R (observable f (Y n z)) ∂P n) atTop
        (𝓝 (∫ z, truncateValue R (observable f (X z)) ∂μ))) :
    Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop
      (𝓝 (∫ z, observable f (X z) ∂μ)) := by
  let K := ⋃ i : Fin 2, (fun y : Fin 2 → d → ℝ => y i) '' tsupport f
  have hK : IsCompact K := isCompact_iUnion fun i => hs.image (continuous_apply i)
  obtain ⟨B,hB⟩ := h4 K hK
  obtain ⟨A,hA⟩ := (hs.image hf).isBounded.exists_norm_le
  have hC (y : Fin 2 → d → ℝ) : |f y| ≤ max A 0 := by
    by_cases h : f y = 0
    · rw [h,abs_zero]
      exact le_max_right _ _
    rw [← Real.norm_eq_abs]
    exact (hA (f y) ⟨y,subset_tsupport _ h,rfl⟩).trans (le_max_left _ _)
  have hw (y : Fin 2 → d → ℝ) (h : f y ≠ 0) (i : Fin 2) : y i ∈ K :=
    mem_iUnion.mpr ⟨i,y,subset_tsupport _ h,rfl⟩
  refine untruncate_quadratic P (fun n z => observable f (Y n z))
    (fun n z => ((Y n z ∩ K).ncard : ℝ)) hi hj (fun n => (hB n).1)
    (C := max A 0) ?_ (fun n => (hB n).2) ht
  intro n
  refine ae_of_all _ fun z => ?_
  change |observable f (Y n z)| ≤ max A 0 * ((Y n z ∩ K).ncard : ℝ)^2
  rw [Set.ncard_eq_toFinset_card _ (hy n z K hK)]
  exact second_observable_bound (hy n z K hK) hw (le_max_right _ _) hC

#print axioms pair_expectation_limit

end Paper2.Period
