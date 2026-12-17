import Pilot.Paper2Full.PeriodTestIntegrable
import Pilot.Paper2Full.PeriodWeakCluster

/-!
# Measurability and integrability from the counting law

The observations are recovered from the raw Euclidean counting measure.
Compact fourth moments suffice for integrability of tests of orders one and two.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3400000
variable {Ω : Type} {d : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_from_counts (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hm : Measurable (fun z => (coordinateConfig (X z) (hx z)).val)) :
    (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z))) ∧
    (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z))) := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  have hξ : Measurable (fun z => coordinateConfig (X z) (hx z)) := by
    have h := measurable_localize.comp hm
    simpa only [Function.comp_def,localize_config] using h
  constructor
  · intro f hf hs
    have h := (continuous_singletonTest hf hs).measurable.comp hξ
    simpa only [Function.comp_def,singletonTest_integral _ _ hf hs] using h
  · intro f hf hs
    obtain ⟨G,hg,he⟩ := pair_continuous_representative hf hs
    simpa only [Function.comp_def,he] using hg.measurable.comp hξ

theorem count_integrable_of_fourth [IsProbabilityMeasure μ] (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hm : Measurable (fun z => (coordinateConfig (X z) (hx z)).val))
    (h4 : ∀ K : Set (Fin d → ℝ), IsCompact K →
      Integrable (fun z => ((X z ∩ K).ncard : ℝ)^4) μ) (r : ℝ) :
    Integrable (fun z => massAt X hx r z ^ 2) μ := by
  let K := window (Fin d) r
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hk : IsCompact K := compact_window r
  have hs : MeasurableSet (e ⁻¹' K) := hk.measurableSet.preimage e.continuous.measurable
  have hem (z : Ω) : massAt X hx r z = ((X z ∩ K).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (hx z K hk)]
    rfl
  have hm' : Measurable (fun z => ((X z ∩ K).ncard : ℝ)) := by
    have h := ((Measure.measurable_coe hs).comp hm).ennreal_toReal
    have hcount : (fun z => (((coordinateConfig (X z) (hx z)).val (e ⁻¹' K)).toReal)) =
        (fun z => ((X z ∩ K).ncard : ℝ)) := by
      funext z
      have he := congrArg ENNReal.toReal (coordinate_count (X z) (hx z) hk)
      rw [ENNReal.toReal_natCast] at he
      exact he
    rw [← hcount]
    exact h
  simp only [hem]
  apply ((integrable_const (1 : ℝ)).add (h4 _ hk)).mono' (hm'.pow_const 2).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  let x : ℝ := (X z ∩ K).ncard
  change ‖x^2‖ ≤ 1 + x^4
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (x^2 - 1)]

theorem integrable_from_counts {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]
    (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)] (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (hm : ∀ n, Measurable (fun z => (coordinateConfig (Y n z) (hy n z)).val))
    (h4 : ∀ C : Set (Space d), IsCompact C → ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ C)^4 ∂(P n).map (fun z => (coordinateConfig (Y n z) (hy n z)).val)) ≤ B) :
    ∀ n, (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (P n)) ∧
      (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Integrable (fun z => observable f (Y n z)) (P n)) := by
  intro n
  have h4' (K : Set (Fin d → ℝ)) (hk : IsCompact K) :
      Integrable (fun z => ((Y n z ∩ K).ncard : ℝ)^4) (P n) := by
    obtain ⟨_,h⟩ := coordinate_fourth P Y hy hm h4 K hk
    exact (h n).1
  have hi := count_integrable_of_fourth (Y n) (hy n) (hm n) h4'
  obtain ⟨hm1,hm2⟩ := measurable_from_counts (Y n) (hy n) (hm n)
  exact ⟨fun f hf hs => test_integrable (by decide : 1 ≤ 2) (Y n) (hy n) (fun r _ => hi r)
    f hf hs (hm1 f hf hs),fun f hf hs => test_integrable le_rfl (Y n) (hy n) (fun r _ => hi r)
    f hf hs (hm2 f hf hs)⟩

#print axioms measurable_from_counts
#print axioms count_integrable_of_fourth
#print axioms integrable_from_counts
end Paper2.Period
