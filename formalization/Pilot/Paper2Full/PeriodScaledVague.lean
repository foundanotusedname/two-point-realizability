import Pilot.Paper2Full.PeriodMomentVague
import Pilot.Paper2Full.PeriodScaledTests

/-!
# Vague convergence after intensity normalization

Every dilation is a bijection. In particular it preserves the condition
that the coordinates of each contributing tuple are pairwise distinct.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2400000
variable {d k Ω : Type} [Fintype d] [Fintype k] [MeasurableSpace Ω]
  {μ : Measure Ω} {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem dilated_integrable (X : Ω → Set (d → ℝ)) {a : ℝ} (ha : a ≠ 0)
    (hi : ∀ g : (k → d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      Integrable (fun z => observable g (X z)) μ)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun z => observable f (dilatedSet a (X z))) μ := by
  simp only [observable_dilated ha]
  apply hi _ (hf.comp (continuous_const.smul continuous_id))
  have hc : Continuous (fun y : k → d → ℝ => a⁻¹ • y) := continuous_const.smul continuous_id
  apply (hs.image hc).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hs.image hc).isClosed
  exact fun x hx => ⟨a • x,subset_tsupport f hx,inv_smul_smul₀ ha x⟩

theorem vague_normalized_moments (X : Ω → Set (d → ℝ))
    (Y : ∀ n, Ξ n → Set (d → ℝ)) (P : ∀ n, Measure (Ξ n))
    (hx : ∀ z, ∀ K : Set (d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hp : ∀ n, a n ≠ 0)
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
        (∫ y, f y ∂β n) = ∫ z, observable f (dilatedSet (a n) (Y n z)) ∂P n) ∧
      Tendsto (fun n => momentCoordinates (β n)) atTop (𝓝 (momentCoordinates α)) := by
  refine vague_factorial_moments X (fun n z => dilatedSet (a n) (Y n z)) P hx
    (fun n z => dilated_finite (hp n) _ (hy n z)) hi ?_ ?_
  · intro n f hf hs
    exact dilated_integrable (Y n) (hp n) (hj n) hf hs
  · intro f hf hs
    exact scaled_moment_limit Y P hy ha hj (fun g => ∫ z, observable g (X z) ∂μ) ht hf hs

#print axioms dilated_integrable
#print axioms vague_normalized_moments

end Paper2.Period
