import Pilot.Paper2Full.PeriodLaplaceCoordinates
import Pilot.Paper2Full.PeriodLawCube
import Pilot.Paper2Full.VagueLaw

/-!
# Laplace tests imply weak convergence of locally finite laws

The initial topology of signed tests is recovered from positive tests by
subtracting the negative part. The countable cube is used for weak
convergence only, with no assumption that its image is closed.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3500000
variable {d : ℕ}

variable [MeasurableSpace (LocalConfig d)] [OpensMeasurableSpace (LocalConfig d)]

theorem weak_from_laplace (μ : ProbabilityMeasure (LocalConfig d))
    (ν : ℕ → ProbabilityMeasure (LocalConfig d))
    (h : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ ξ, Real.exp (-localIntegral ξ f) ∂(ν n : Measure (LocalConfig d))) atTop
        (𝓝 (∫ ξ, Real.exp (-localIntegral ξ f) ∂(μ : Measure (LocalConfig d))))) :
    Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨F,e,hF,he,ht⟩ := laplace_inducing d
  have hprod (s : List CoordinateIndex) : ∃ f : Space d → ℝ,
      Continuous f ∧ HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧
      ∀ ξ, coordinateProduct s (e ξ) = Real.exp (-localIntegral ξ f) := by
    induction s with
    | nil =>
        refine ⟨0,continuous_zero,HasCompactSupport.zero,fun _ => le_rfl,fun ξ => ?_⟩
        simp [coordinateProduct,localIntegral]
    | cons i s ih =>
        obtain ⟨f,hc,hs,hn,hp⟩ := ih
        refine ⟨F i + f,(hF i).1.add hc,(hF i).2.1.add hs,
          fun y => add_nonneg ((hF i).2.2 y) (hn y),fun ξ => ?_⟩
        change (e ξ i).val * coordinateProduct s (e ξ) = _
        rw [he,hp,← Real.exp_add,← neg_add]
        unfold localIntegral
        rw [integral_add' (local_test_integrable ξ (hF i).1 (hF i).2.1) (local_test_integrable ξ hc hs)]
  apply law_from_products ht μ ν
  intro s
  obtain ⟨f,hc,hs,hn,hp⟩ := hprod s
  simp only [hp]
  exact h f hc hs hn

#print axioms weak_from_laplace

end Paper2.Period
