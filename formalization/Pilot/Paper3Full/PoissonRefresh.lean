import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! Resampling one coordinate of an independent family preserves its law.
The index set need not be countable and the marginal distributions may vary.
This permits integration in a single window while keeping every other window fixed. -/
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonRefresh
variable {ι E : Type} [DecidableEq ι] [MeasurableSpace E]

theorem update_measurable (i : ι) :
    Measurable (fun p : (ι → E) × E => Function.update p.1 i p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
    exact measurable_snd
  · simp only [Function.update_of_ne hk]
    exact (measurable_pi_apply k).comp measurable_fst

variable (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

theorem refresh (i : ι) :
    MeasurePreserving (fun p : (ι → E) × E => Function.update p.1 i p.2)
      ((Measure.infinitePi μ).prod (μ i)) (Measure.infinitePi μ) := by
  let U := fun p : (ι → E) × E => Function.update p.1 i p.2
  have hm : Measurable U := update_measurable i
  refine ⟨hm,Measure.eq_infinitePi μ (fun s t ht => ?_)⟩
  have hs : MeasurableSet (Set.pi (s : Set ι) t) :=
    .pi s.countable_toSet (fun k hk => ht k hk)
  rw [Measure.map_apply hm hs]
  by_cases hi : i ∈ s
  · have he : U ⁻¹' Set.pi (s : Set ι) t =
        Set.pi (↑(s.erase i) : Set ι) t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,mem_coe,mem_erase,U]
      constructor
      · intro h
        refine ⟨fun k hk => ?_,?_⟩
        · simpa only [Function.update_of_ne hk.1] using h k hk.2
        · simpa only [Function.update_self] using h i hi
      · rintro ⟨h,g⟩ k hk
        by_cases hki : k = i
        · subst k
          simpa only [Function.update_self] using g
        · rw [Function.update_of_ne hki]
          exact h k ⟨hki,hk⟩
    rw [he,Measure.prod_prod,Measure.infinitePi_pi μ (s := s.erase i) (t := t)
      (fun k hk => ht k (mem_of_mem_erase hk))]
    exact Finset.prod_erase_mul _ _ hi
  · have he : U ⁻¹' Set.pi (s : Set ι) t =
        Set.pi (s : Set ι) t ×ˢ (Set.univ : Set E) := by
      ext p
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,mem_coe,U,Set.mem_univ,and_true]
      have hki (k : ι) (hk : k ∈ s) : k ≠ i := fun e => hi (e ▸ hk)
      exact ⟨fun h k hk => by simpa only [Function.update_of_ne (hki k hk)] using h k hk,
        fun h k hk => by rw [Function.update_of_ne (hki k hk)]; exact h k hk⟩
    rw [he,Measure.prod_prod,Measure.infinitePi_pi μ ht,measure_univ,mul_one]

theorem refresh_integral (i : ι) {f : (ι → E) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.infinitePi μ) =
      ∫⁻ ω, ∫⁻ z, f (Function.update ω i z) ∂μ i ∂Measure.infinitePi μ := by
  have h := refresh μ i
  have he := lintegral_map (μ := (Measure.infinitePi μ).prod (μ i)) hf h.measurable
  rw [h.map_eq] at he
  exact he.trans (lintegral_prod _ (hf.comp h.measurable).aemeasurable)

#print axioms update_measurable
#print axioms refresh
#print axioms refresh_integral
end Paper3.PoissonRefresh
end
