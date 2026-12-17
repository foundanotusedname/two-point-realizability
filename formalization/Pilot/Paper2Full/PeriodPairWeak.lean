import Pilot.Paper2Full.PeriodPairKernel
import Pilot.Paper2Full.PeriodPairTails

/-! Passage to compact pair tests, including tests supported across the diagonal. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2100000
variable {Ω : Type} {d : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem weak_pair_expectation_limit (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (h4 : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, ∀ n,
      Integrable (fun z => ((Y n z ∩ K).ncard : ℝ)^4) (P n) ∧
      (∫ z, ((Y n z ∩ K).ncard : ℝ)^4 ∂P n) ≤ B)
    {f : (Fin 2 → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hi : Integrable (fun z => observable f (X z)) μ)
    (hj : ∀ n, Integrable (fun z => observable f (Y n z)) (P n))
    (ht : ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ z, F (coordinateConfig (Y n z) (hy n z)) ∂P n) atTop
        (𝓝 (∫ z, F (coordinateConfig (X z) (hx z)) ∂μ))) :
    Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop
      (𝓝 (∫ z, observable f (X z) ∂μ)) := by
  obtain ⟨G,hg,he⟩ := pair_continuous_representative hf hs
  refine pair_expectation_limit P X Y hy h4 hf hs hi hj ?_
  intro R hr
  have h := ht (fun ξ => truncateValue R (G ξ)) ((continuous_truncateValue R).comp hg)
    ⟨R,fun _ => truncateValue_bound hr.le _⟩
  simpa only [he] using h

#print axioms weak_pair_expectation_limit
end Paper2.Period
