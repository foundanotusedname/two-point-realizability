import Pilot.Paper2Full.PeriodControl
import Pilot.Paper2Full.PeriodExtension

/-!
# Determining classes for convergence of periodic templates

The test families are independent of the approximating sequence. For the
identity and clipped exponential the majorants are ordinary factorial
moments in the same tuple space.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2500000
variable {d k Ω : Type} [Fintype d] [DecidableEq d] [Fintype k] [MeasurableSpace Ω]

theorem test_class {μ : Measure Ω} (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (P : ((k → d → ℝ) → ℝ) → Prop) (hp : P 0)
    (G : ℝ → ℝ) (hc : Continuous G) (hG : ∀ a b, |G a - G b| ≤ |a - b|)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → P f →
      Integrable (fun x => G (observable f (X x))) μ)
    (hh : ∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      Integrable (fun x => observable H (X x)) μ) :
    ∃ (F : ℕ → ℕ → (k → d → ℝ) → ℝ) (H : ℕ → (k → d → ℝ) → ℝ),
      (∀ n j, Continuous (F n j) ∧ HasCompactSupport (F n j) ∧ P (F n j)) ∧
      (∀ n, Continuous (H n) ∧ HasCompactSupport (H n) ∧ (∀ x, 0 ≤ H n x)) ∧
      ∀ (m : ℕ → ℕ) (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
        (∀ l, IsUnit (basis (V l)).det) →
        (∀ n j, Tendsto (fun l => average (F n j) G (V l)) atTop
          (𝓝 (∫ x, G (observable (F n j) (X x)) ∂μ))) →
        (∀ n, Tendsto (fun l => average (H n) id (V l)) atTop
          (𝓝 (∫ x, observable (H n) (X x) ∂μ))) →
        ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → P f →
          Tendsto (fun l => average f G (V l)) atTop (𝓝 (∫ x, G (observable f (X x)) ∂μ)) := by
  obtain ⟨F,H,hF,hH,ht⟩ := determining_family P hp
  refine ⟨F,H,hF,hH,?_⟩
  intro m V hv h1 h2
  apply ht (fun l f => average f G (V l)) (fun f => ∫ x, G (observable f (X x)) ∂μ)
    (fun l f => average f id (V l)) (fun f => ∫ x, observable f (X x) ∂μ) h1 h2
  intro f g h hf sf pf hg sg pg hk sk pk δ _ he
  constructor
  · apply integrated_difference (μ := μ) (fun F x => observable F (X x))
      (f := f) (g := g) (H := h) G hG (hi f hf sf pf) (hi g hg sg pg) (hh h hk sk pk)
    exact ae_of_all _ fun x => observable_difference (hx x) sf sg sk he
  · exact fun l => average_difference (hv l) hf sf hg sg hk sk G hc hG he

#print axioms test_class

end Paper2.Period
