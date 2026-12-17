import Pilot.Paper2Full.PeriodSample

/-!
# Interior averages and deterministic choice of a sample

For a measurable action preserving the target law, the mean of an observable
integrated over interior centers is its original mean times the interior
volume. The resulting statistics on independent cells can be approximated
simultaneously, even with a boundary error depending on every cell.
-/

open MeasureTheory Filter
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1600000

variable {Y Ω ι : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]

/-- An arbitrary integrable observable of a stationary law may be averaged
on any finite measure space of observation centers. -/
theorem stationary_cell (T : Y → Ω → Ω) (ht : Measurable T.uncurry)
    (hp : ∀ y, MeasurePreserving (T y) μ μ)
    (f : Ω → ℝ) (hf : Measurable f) (hi : Integrable f μ) :
    Measurable (fun x => ∫ y, f (T y x) ∂ν) ∧
    Integrable (fun x => ∫ y, f (T y x) ∂ν) μ ∧
    (∫ x, ∫ y, f (T y x) ∂ν ∂μ) = ν.real Set.univ * ∫ x, f x ∂μ := by
  let G (y : Y) (x : Ω) := f (T y x)
  have hG : Measurable G.uncurry := hf.comp ht
  have he (g : Ω → ℝ) (hg : Measurable g) (y : Y) :
      (∫ x, g (T y x) ∂μ) = ∫ x, g x ∂μ := by
    rw [← integral_map (hp y).measurable.aemeasurable hg.aestronglyMeasurable, (hp y).map_eq]
  have hj : Integrable G.uncurry (ν.prod μ) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun y => ((hp y).integrable_comp hf.aestronglyMeasurable).mpr hi, ?_⟩
    change Integrable (fun y => ∫ x, ‖f (T y x)‖ ∂μ) ν
    simp only [he (fun x => ‖f x‖) hf.norm]
    exact integrable_const _
  refine ⟨hG.stronglyMeasurable.integral_prod_left'.measurable, hj.integral_prod_right, ?_⟩
  change (∫ x, ∫ y, G y x ∂ν ∂μ) = _
  rw [← integral_integral_swap (f := G) hj]
  simp only [G, he f hf, integral_const, smul_eq_mul]

/-- Simultaneous choice for any finite list of stationary observations.
`B` controls the absolute error from all boundary centers in the sample.
Its dependence on the entire sequence does not require independence. -/
theorem stationary_selection [Fintype ι]
    (T : Y → Ω → Ω) (ht : Measurable T.uncurry)
    (hp : ∀ y, MeasurePreserving (T y) μ μ)
    (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (B : ℕ → (ℕ → Ω) → ℝ)
    (hb : ∀ K, Integrable (B K) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hn : ∀ K, 0 ≤ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] B K) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ᶠ K in atTop, (∫ w, B K w ∂Measure.infinitePi (fun _ : ℕ => μ)) ≤ ε / 2)
    (hstrip : ∀ i, |ν.real Set.univ * (∫ x, f i x ∂μ) - ∫ x, f i x ∂μ| ≤ ε)
    (E : ℕ → (ℕ → Ω) → ι → ℝ)
    (he : ∀ K, ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ i, |E K w i| ≤ B K w)
    (good : ℕ → (ℕ → Ω) → Prop)
    (hgood : ∀ K, ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ), good K w) :
    ∀ᶠ K in atTop, ∃ w, good K w ∧ ∀ i,
      |(∑ j ∈ _root_.Finset.range (m K), ∫ y, f i (T y (w j)) ∂ν) / (m K : ℝ) + E K w i -
        ∫ x, f i x ∂μ| < 2 * ε := by
  let F (i : ι) (x : Ω) := ∫ y, f i (T y x) ∂ν
  have H (i : ι) := stationary_cell (ν := ν) T ht hp (f i) (hf i) (hi i)
  have hs := select_product_cells μ F (fun i => (H i).1) (fun i => (H i).2.1)
    m hm B hb hn hε hsmall (fun K w => good K w ∧ ∀ i, |E K w i| ≤ B K w)
    (fun K => (hgood K).and (he K))
  filter_upwards [hs] with K hK
  obtain ⟨w, ⟨hw, hE⟩, _, _, h⟩ := hK
  refine ⟨w, hw, fun i => ?_⟩
  have h₁ := h i
  have h₂ := abs_le.mp (hE i)
  have h₃ := abs_le.mp (hstrip i)
  have hav : (∫ x, F i x ∂μ) = ν.real Set.univ * ∫ x, f i x ∂μ := (H i).2.2
  rw [hav] at h₁
  change |(∑ j ∈ _root_.Finset.range (m K), F i (w j)) / (m K : ℝ) + E K w i - ∫ x, f i x ∂μ| < _
  rw [← lt_sub_iff_add_lt, abs_lt] at h₁
  rw [abs_lt]
  constructor <;> linarith

#print axioms stationary_cell
#print axioms stationary_selection

end Paper2.Period
