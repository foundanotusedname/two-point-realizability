import Pilot.Paper2Full.PeriodControl
import Pilot.Paper2Full.PeriodExtension

/-!
# A determining family for laws on varying probability spaces

Every member of the sequence is tested against the same countable family.
The error bound uses that member's own moment on the compact majorant.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2400000
variable {d k Ω : Type} [Fintype d] [Fintype k] [MeasurableSpace Ω]
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)]

theorem law_test_family {μ : Measure Ω} (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (P : ((k → d → ℝ) → ℝ) → Prop) (hp : P 0)
    (G : ℝ → ℝ) (hG : ∀ a b, |G a - G b| ≤ |a - b|)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → P f →
      Integrable (fun x => G (observable f (X x))) μ)
    (hh : ∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      Integrable (fun x => observable H (X x)) μ) :
    ∃ (F : ℕ → ℕ → (k → d → ℝ) → ℝ) (H : ℕ → (k → d → ℝ) → ℝ),
      (∀ n j, Continuous (F n j) ∧ HasCompactSupport (F n j) ∧ P (F n j)) ∧
      (∀ n, Continuous (H n) ∧ HasCompactSupport (H n) ∧ (∀ x, 0 ≤ H n x)) ∧
      ∀ (Y : ∀ l, Ξ l → Set (d → ℝ)) (ν : ∀ l, Measure (Ξ l)),
        (∀ l z, ∀ C : Set (d → ℝ), IsCompact C → (Y l z ∩ C).Finite) →
        (∀ l, ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → P f →
          Integrable (fun z => G (observable f (Y l z))) (ν l)) →
        (∀ l, ∀ h : (k → d → ℝ) → ℝ, Continuous h → HasCompactSupport h → (∀ x, 0 ≤ h x) →
          Integrable (fun z => observable h (Y l z)) (ν l)) →
        (∀ n j, Tendsto (fun l => ∫ z, G (observable (F n j) (Y l z)) ∂ν l) atTop
          (𝓝 (∫ x, G (observable (F n j) (X x)) ∂μ))) →
        (∀ n, Tendsto (fun l => ∫ z, observable (H n) (Y l z) ∂ν l) atTop
          (𝓝 (∫ x, observable (H n) (X x) ∂μ))) →
        ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → P f →
          Tendsto (fun l => ∫ z, G (observable f (Y l z)) ∂ν l) atTop
            (𝓝 (∫ x, G (observable f (X x)) ∂μ)) := by
  obtain ⟨F,H,hF,hH,ht⟩ := determining_family P hp
  refine ⟨F,H,hF,hH,?_⟩
  intro Y ν hy hiy hhy h1 h2
  apply ht (fun l f => ∫ z, G (observable f (Y l z)) ∂ν l)
    (fun f => ∫ x, G (observable f (X x)) ∂μ)
    (fun l f => ∫ z, observable f (Y l z) ∂ν l)
    (fun f => ∫ x, observable f (X x) ∂μ) h1 h2
  intro f g h hf sf pf hg sg pg hk sk pk δ _ he
  constructor
  · apply integrated_difference (μ := μ) (fun F x => observable F (X x))
      (f := f) (g := g) (H := h) G hG (hi f hf sf pf) (hi g hg sg pg) (hh h hk sk pk)
    exact ae_of_all _ fun x => observable_difference (hx x) sf sg sk he
  · intro l
    apply integrated_difference (μ := ν l) (fun F z => observable F (Y l z))
      (f := f) (g := g) (H := h) G hG (hiy l f hf sf pf) (hiy l g hg sg pg) (hhy l h hk sk pk)
    exact ae_of_all _ fun z => observable_difference (hy l z) sf sg sk he

#print axioms law_test_family

end Paper2.Period
