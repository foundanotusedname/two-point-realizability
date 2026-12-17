import Pilot.Paper2Full.PeriodMomentMeasure

/-!
# Vague convergence of the factorial moment measures

The reference and approximating measures represent the expectations of
all ordered distinct-tuple tests. We use the initial topology of compact
continuous tests, as for the local configuration space.
-/

open Set MeasureTheory Filter Topology CompactlySupported CompactlySupportedContinuousMap
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2400000
variable {d k Ω : Type} [Fintype d] [Fintype k] [MeasurableSpace Ω]
  {μ : Measure Ω} {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

def momentCoordinates (α : Measure (k → d → ℝ)) (f : C_c((k → d → ℝ), ℝ)) : ℝ :=
  ∫ y, f y ∂α

theorem vague_factorial_moments (X : Ω → Set (d → ℝ))
    (Y : ∀ n, Ξ n → Set (d → ℝ)) (P : ∀ n, Measure (Ξ n))
    (hx : ∀ z, ∀ K : Set (d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (X z)) μ)
    (hj : ∀ n, ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (P n))
    (ht : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop
        (𝓝 (∫ z, observable f (X z) ∂μ))) :
    ∃ (α : Measure (k → d → ℝ)) (β : ℕ → Measure (k → d → ℝ)),
      IsLocallyFiniteMeasure α ∧ (∀ n, IsLocallyFiniteMeasure (β n)) ∧
      (∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        (∫ y, f y ∂α) = ∫ z, observable f (X z) ∂μ) ∧
      (∀ n, ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        (∫ y, f y ∂β n) = ∫ z, observable f (Y n z) ∂P n) ∧
      Tendsto (fun n => momentCoordinates (β n)) atTop (𝓝 (momentCoordinates α)) := by
  obtain ⟨α,hα,eα⟩ := factorial_measure_exists X hx hi
  choose β hβ eβ using fun n => factorial_measure_exists (Y n) (hy n) (hj n)
  refine ⟨α,β,hα,hβ,eα,eβ,tendsto_pi_nhds.mpr ?_⟩
  intro f
  have he : (fun n => momentCoordinates (β n) f) =
      fun n => ∫ z, observable (fun y => f y) (Y n z) ∂P n :=
    funext fun n => eβ n (fun y => f y) f.continuous f.hasCompactSupport
  have ha : momentCoordinates α f = ∫ z, observable (fun y => f y) (X z) ∂μ :=
    eα (fun y => f y) f.continuous f.hasCompactSupport
  rw [he,ha]
  exact ht (fun y => f y) f.continuous f.hasCompactSupport

#print axioms momentCoordinates
#print axioms vague_factorial_moments

end Paper2.Period
