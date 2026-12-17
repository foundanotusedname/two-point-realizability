import Pilot.Paper2Full.PeriodShiftLimit
import Pilot.Paper2Full.PeriodStationaryCoordinates
import Pilot.Paper2Full.PeriodIdentifyIntensity
import Pilot.Paper2Full.PeriodSaturatedCluster

/-! Recover all fixed-template intensity limits and the saturated test subsequences. -/
open scoped ENNReal
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Saturation
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 5200000
variable {d : ℕ} [Nonempty (Fin d)] {Λ : Type} [MeasurableSpace Λ]
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)]

theorem cluster_limits_from_counts {m : ℕ → ℕ} {W : ∀ l, Matrix (Fin d) (Fin d ⊕ Fin (m l)) ℝ}
    (hw : ∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) :
      ∀ (Y : ∀ l, ℕ → Ξ l → Set (Fin d → ℝ)) (P : ∀ l, ℕ → ProbabilityMeasure (Ξ l))
        (R : ℕ → ℕ → ℝ)
        (hy : ∀ l j z, ∀ C : Set (Fin d → ℝ), IsCompact C → (Y l j z ∩ C).Finite)
        (U : ∀ l, ℕ → (Fin d → ℝ) → Ξ l → Ξ l),
        (∀ l k, Measurable (fun z => (coordinateConfig (Y l k z) (hy l k z)).val)) →
        (∀ l k x, MeasurePreserving (U l k x) (P l k : Measure (Ξ l)) (P l k : Measure (Ξ l))) →
        (∀ l k x uSample y, y ∈ Y l k (U l k x uSample) ↔ x + y ∈ Y l k uSample) →
        (∀ l, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, density (W l) - ε ≤ R l k) →
        (∀ l j, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
          (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y l j z)
            ∂(P l j : Measure (Ξ l))) = R l j * ∫ y, g y ∂volume) →
        (∀ l, ∀ C : Set (Space d), IsCompact C → ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ k,
          (∫⁻ ξ, (ξ C)^4 ∂(P l k : Measure (Ξ l)).map
            (fun z => (coordinateConfig (Y l k z) (hy l k z)).val)) ≤ B) →
        (∀ l, ∀ i : ℕ → ℕ, StrictMono i →
          ∃ (j : ℕ → ℕ) (B : ProbabilityMeasure Λ) (Z : Λ → Set (Fin d → ℝ)),
            StrictMono j ∧ (∀ᵐ z ∂(B : Measure Λ), supported (W l) (Z z)) ∧
            ∃ hZ : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Z z ∩ K).Finite,
              Measurable (fun z => (coordinateConfig (Z z) (hZ z)).val) ∧
              ∀ F : Measure (Space d) → ℝ, Measurable F →
                Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ c, ∀ ξ, |F ξ| ≤ c) →
                Tendsto (fun n => ∫ ξ, F ξ ∂(P l (i (j n)) : Measure (Ξ l)).map
                  (fun z => (coordinateConfig (Y l (i (j n)) z) (hy l (i (j n)) z)).val)) atTop
                  (𝓝 (∫ ξ, F ξ ∂(B : Measure Λ).map
                    (fun z => (coordinateConfig (Z z) (hZ z)).val)))) →
        (∀ l, Tendsto (R l) atTop (𝓝 (density (W l)))) ∧
          (∀ l, ∀ i : ℕ → ℕ, StrictMono i →
          ∃ (j : ℕ → ℕ) (B : ProbabilityMeasure Λ) (Z : Λ → Set (Fin d → ℝ)),
            StrictMono j ∧ Tendsto (fun n => R l (i (j n))) atTop (𝓝 (density (W l))) ∧
            Measurable (fun z => Measure.count.restrict (Z z)) ∧
            (∀ v : Fin d → ℝ, (B : Measure Λ).map (fun z => (Measure.count.restrict (Z z)).map (v + ·)) =
              (B : Measure Λ).map (fun z => Measure.count.restrict (Z z))) ∧
            (∀ᵐ z ∂(B : Measure Λ), supported (W l) (Z z)) ∧
            intensity (B : Measure Λ) (fun z => Measure.count.restrict (Z z)) = density (W l) ∧
            (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              Tendsto (fun n => ∫ z, observable f (Y l (i (j n)) z) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, observable f (Z z) ∂(B : Measure Λ)))) ∧
            (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              Tendsto (fun n => ∫ z, observable f (Y l (i (j n)) z) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, observable f (Z z) ∂(B : Measure Λ)))) ∧
            (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
              Tendsto (fun n => ∫ z, Real.exp (-observable f (Y l (i (j n)) z)) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, Real.exp (-observable f (Z z)) ∂(B : Measure Λ))))) := by
  intro Y P R hy U hm hUp hU hlo hmeanY h4 hc
  have hI (l : ℕ) := integrable_from_counts (Ξ := fun _ => Ξ l) (fun k => (P l k : Measure (Ξ l)))
    (Y l) (hy l) (hm l) (h4 l)
  have hi1 (l k : ℕ) := (hI l k).1
  have hi2 (l k : ℕ) := (hI l k).2
  have hcluster : ∀ l, ∀ i : ℕ → ℕ, StrictMono i →
          ∃ (j : ℕ → ℕ) (B : ProbabilityMeasure Λ) (Z : Λ → Set (Fin d → ℝ)),
            StrictMono j ∧ Tendsto (fun n => R l (i (j n))) atTop (𝓝 (density (W l))) ∧
            Measurable (fun z => Measure.count.restrict (Z z)) ∧
            (∀ v : Fin d → ℝ, (B : Measure Λ).map (fun z => (Measure.count.restrict (Z z)).map (v + ·)) =
              (B : Measure Λ).map (fun z => Measure.count.restrict (Z z))) ∧
            (∀ᵐ z ∂(B : Measure Λ), supported (W l) (Z z)) ∧
            intensity (B : Measure Λ) (fun z => Measure.count.restrict (Z z)) = density (W l) ∧
            (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              Tendsto (fun n => ∫ z, observable f (Y l (i (j n)) z) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, observable f (Z z) ∂(B : Measure Λ)))) ∧
            (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
              Tendsto (fun n => ∫ z, observable f (Y l (i (j n)) z) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, observable f (Z z) ∂(B : Measure Λ)))) ∧
            (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
              Tendsto (fun n => ∫ z, Real.exp (-observable f (Y l (i (j n)) z)) ∂(P l (i (j n)) : Measure (Ξ l)))
                atTop (𝓝 (∫ z, Real.exp (-observable f (Z z)) ∂(B : Measure Λ)))) := by
    intro l i hi'
    obtain ⟨j,B,Z,hj,hsZ,hZ,hmraw,hwZ⟩ := hc l i hi'
    let D := fun z => (coordinateConfig (Z z) (hZ z)).val
    haveI : IsProbabilityMeasure ((B : Measure Λ).map D) := isProbabilityMeasure_map hmraw.aemeasurable
    have hloc : ∀ᵐ ξ ∂(B : Measure Λ).map D, IsLocallyFiniteMeasure ξ := by
      have hmeas : MeasurableSet {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} :=
        measurable_locally_finite_locus d
      exact (ae_map_iff hmraw.aemeasurable hmeas).mpr
        (ae_of_all _ fun z => (coordinateConfig (Z z) (hZ z)).property)
    have hpraw := weak_law_translation
      (fun n => (P l (i (j n)) : Measure (Ξ l)).map
        (fun z => (coordinateConfig (Y l (i (j n)) z) (hy l (i (j n)) z)).val))
      ((B : Measure Λ).map D) hloc
      (fun n => coordinate_law_translation (Y l (i (j n))) (hy l (i (j n))) (hm l (i (j n)))
        (U l (i (j n)))
        (hUp l (i (j n))) (hU l (i (j n)))) hwZ
    obtain ⟨hmZ,hpZ⟩ := coordinate_stationary (μ := (B : Measure Λ)) Z hZ hmraw hpraw
    letI : Nonempty (Fin (m l)) := ⟨⟨0,lt_of_lt_of_le (by decide : 0 < 3) (hw l).1⟩⟩
    have hB (C : Set (Space d)) (hC : IsCompact C) : ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ n,
        (∫⁻ ξ, (ξ C)^4 ∂(P l (i (j n)) : Measure (Ξ l)).map
          (fun z => (coordinateConfig (Y l (i (j n)) z) (hy l (i (j n)) z)).val)) ≤ A := by
      obtain ⟨A,hA,ha⟩ := h4 l C hC
      exact ⟨A,hA,fun n => ha (i (j n))⟩
    obtain ⟨heZ,hseq⟩ := identify_cluster_intensity (μ := (B : Measure Λ)) (Ξ := fun _ => Ξ l) (hw l).2.1
      (fun n => (P l (i (j n)) : Measure (Ξ l))) Z (fun n => Y l (i (j n))) hZ
      (fun n => hy l (i (j n))) hmZ hpZ hsZ (fun n => hm l (i (j n))) hB
      (fun n => hi1 l (i (j n))) (R := fun n => R l (i (j n)))
      (fun ε hε => (hi'.tendsto_atTop.comp hj.tendsto_atTop).eventually (hlo l ε hε))
      (fun n => hmeanY l (i (j n))) hwZ
    refine ⟨j,B,Z,hj,hseq,hmZ,hpZ,hsZ,heZ,?_⟩
    exact saturated_cluster_moments (μ := (B : Measure Λ)) (Ξ := fun _ => Ξ l) (hw l).2.1
      (fun n => (P l (i (j n)) : Measure (Ξ l))) Z (fun n => Y l (i (j n))) hZ
      (fun n => hy l (i (j n))) hmZ hpZ hsZ heZ (fun n => hm l (i (j n))) hB
      (fun n => hi1 l (i (j n))) (fun n => hi2 l (i (j n))) hwZ
  have hr (l : ℕ) : Tendsto (R l) atTop (𝓝 (density (W l))) := by
    by_contra hbad
    obtain ⟨S,hS,ho⟩ := not_tendsto_iff_exists_frequently_nmem.mp hbad
    obtain ⟨i,hi,hout⟩ := extraction_of_frequently_atTop ho
    obtain ⟨j,_,_,_,hseq,_⟩ := hcluster l i hi
    obtain ⟨n,hn⟩ := (hseq.eventually_mem hS).exists
    exact hout (j n) hn
  exact ⟨hr,hcluster⟩

#print axioms cluster_limits_from_counts
end Paper2.Period
