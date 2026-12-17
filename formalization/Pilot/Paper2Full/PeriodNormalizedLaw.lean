import Pilot.Paper2Full.PeriodScaledWeak
import Pilot.Paper2Full.PeriodScaledIntensity

/-!
# Normalization of a selected sequence of process laws

The shift of the sequence is made explicit so that all retained laws have
the exact target intensity. The second moment is tested on the entire
product space, including kernels meeting the diagonal.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 4800000
variable {d : ℕ} [Nonempty (Fin d)] {Ω : Type} [MeasurableSpace Ω]
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem normalized_laws (P : ProbabilityMeasure Ω) (Q : ∀ n, ProbabilityMeasure (Ξ n))
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ C : Set (Fin d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (hy : ∀ n z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y n z ∩ C).Finite)
    (hX : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (hY : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (Y n z)))
    (hi1 : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (Q n : Measure (Ξ n)))
    (hm1 : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, observable f (X z) ∂(P : Measure Ω))))
    (hi2 : ∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (Q n : Measure (Ξ n)))
    (hm2 : ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, observable f (X z) ∂(P : Measure Ω))))
    (hl : ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ z, Real.exp (-observable f (Y n z)) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, Real.exp (-observable f (X z)) ∂(P : Measure Ω))))
    {r : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hr : Tendsto r atTop (𝓝 ρ))
    (h : ∀ n, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y n z)
        ∂(Q n : Measure (Ξ n))) = r n * ∫ y, g y ∂volume) :
    ∃ (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (N : ℕ), Tendsto a atTop (𝓝 1) ∧
      (∀ n : ℕ, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
        (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0))
          (dilatedSet (a (n+N)) (Y (n+N) z)) ∂(Q (n+N) : Measure (Ξ (n+N)))) =
          ρ * ∫ y, g y ∂volume) ∧
      Tendsto (fun n => (Q (n+N)).map (measurable_coordinate_config
        (fun z => dilatedSet (a (n+N)) (Y (n+N) z))
        (fun z => dilated_finite (ha (n+N)).ne' _ (hy (n+N) z))
        (dilated_measurable (ha (n+N)).ne' (Y (n+N)) (hY (n+N)))).aemeasurable) atTop
        (𝓝 (P.map (measurable_coordinate_config X hx hX).aemeasurable)) ∧
      (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => ∫ z, observable f (dilatedSet (a (n+N)) (Y (n+N) z))
          ∂(Q (n+N) : Measure (Ξ (n+N)))) atTop (𝓝 (∫ z, observable f (X z) ∂(P : Measure Ω)))) ∧
      (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => ∫ z, observable f (dilatedSet (a (n+N)) (Y (n+N) z))
          ∂(Q (n+N) : Measure (Ξ (n+N)))) atTop (𝓝 (∫ z, observable f (X z) ∂(P : Measure Ω)))) := by
  let ν := fun n => (Q n : Measure (Ξ n))
  obtain ⟨a,ha,ht,N,hN⟩ := exact_intensity_tail Y ν hρ hr h
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  refine ⟨a,ha,N,ht,hN,?_,?_,?_⟩
  · exact (scaled_weak_limit P Q X Y hx hy ht (fun n => (ha n).ne') hX hY hi1
      (fun g hg sg _ => ⟨_,hm1 g hg sg⟩) hl).comp hshift
  · intro f hf sf
    exact (scaled_moment_limit Y ν hy ht hi1
      (fun g => ∫ z, observable g (X z) ∂(P : Measure Ω)) hm1 hf sf).comp hshift
  · intro f hf sf
    exact (scaled_moment_limit Y ν hy ht hi2
      (fun g => ∫ z, observable g (X z) ∂(P : Measure Ω)) hm2 hf sf).comp hshift

#print axioms normalized_laws

end Paper2.Period
