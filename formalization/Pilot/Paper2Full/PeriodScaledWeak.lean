import Pilot.Paper2Full.PeriodMeasurableLaw
import Pilot.Paper2Full.PeriodScaledTests

/-!
# Weak convergence of the laws after a dilation tending to the identity

All limiting tests refer to random simple configurations. The hypothesis
on the moments only concerns the original sequence before dilation.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3000000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem dilated_measurable {a : ℝ} (ha : a ≠ 0) (X : Ω → Set (Fin d → ℝ))
    (hm : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (f : (Fin 1 → Fin d → ℝ) → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) :
    Measurable (fun z => observable f (dilatedSet a (X z))) := by
  simp only [observable_dilated ha]
  apply hm _ (hc.comp (continuous_const.smul continuous_id))
  have hi : Continuous (fun y : Fin 1 → Fin d → ℝ => a⁻¹ • y) := continuous_const.smul continuous_id
  apply (hs.image hi).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hs.image hi).isClosed
  exact fun x hx => ⟨a • x,subset_tsupport f hx,inv_smul_smul₀ ha x⟩

variable [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem scaled_weak_limit (P : ProbabilityMeasure Ω) (Q : ∀ n, ProbabilityMeasure (Ξ n))
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ C : Set (Fin d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (hy : ∀ n z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y n z ∩ C).Finite)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hpos : ∀ n, a n ≠ 0)
    (hX : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (hY : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (Y n z)))
    (hi : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (Q n : Measure (Ξ n)))
    (hm : ∀ H : (Fin 1 → Fin d → ℝ) → ℝ, Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      ∃ c : ℝ, Tendsto (fun n => ∫ z, observable H (Y n z) ∂(Q n : Measure (Ξ n))) atTop (𝓝 c))
    (hl : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ z, Real.exp (-observable f (Y n z)) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, Real.exp (-observable f (X z)) ∂(P : Measure Ω)))) :
    Tendsto (fun n => (Q n).map (measurable_coordinate_config
      (fun z => dilatedSet (a n) (Y n z)) (fun z => dilated_finite (hpos n) _ (hy n z))
      (dilated_measurable (hpos n) (Y n) (hY n))).aemeasurable) atTop
        (𝓝 (P.map (measurable_coordinate_config X hx hX).aemeasurable)) := by
  apply coordinate_weak_limit P Q X (fun n z => dilatedSet (a n) (Y n z)) hx
    (fun n z => dilated_finite (hpos n) _ (hy n z)) hX
    (fun n => dilated_measurable (hpos n) (Y n) (hY n))
  intro f hc hs hp
  exact scaled_laplace_limit Y (fun n => (Q n : Measure (Ξ n))) hy ha hi hm hc hs hp (hl f hc hs hp)

#print axioms dilated_measurable
#print axioms scaled_weak_limit

end Paper2.Period
