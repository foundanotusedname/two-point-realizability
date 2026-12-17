import Pilot.Paper2Full.PeriodSample

/-!
# Stationarity and the partial count assumption

For each box, a partial count dominated by an observation of one translated
sample has the same second moment bound as the original observable. The
same sample may be used for several boxes. Independence is not needed here.
-/

open MeasureTheory Filter
noncomputable section
namespace Paper2.Period

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pull a second moment along a coordinate of the independent product and
a measure-preserving action. -/
theorem sample_second (T : Ω → Ω) (hp : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ)
    (j : ℕ) (N : (ℕ → Ω) → ℝ) (hn : Measurable N)
    (hdom : ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ), |N w| ≤ |f (T (w j))|) :
    Integrable (fun w => N w ^ 2) (Measure.infinitePi (fun _ : ℕ => μ)) ∧
      (∫ w, N w ^ 2 ∂Measure.infinitePi (fun _ : ℕ => μ)) ≤ ∫ x, f x ^ 2 ∂μ := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let S (w : ℕ → Ω) := T (w j)
  have hs : MeasurePreserving S ν μ := hp.comp (cell_product_eval μ j)
  have hme : Measurable (fun x => f x ^ 2) := hf.pow_const _
  have hs2 : Integrable (fun w => f (S w) ^ 2) ν :=
    (hs.integrable_comp hme.aestronglyMeasurable).mpr hi
  have hl : ∀ᵐ w ∂ν, N w ^ 2 ≤ f (S w) ^ 2 := by
    filter_upwards [hdom] with w hw
    exact sq_le_sq.mpr hw
  have hN : Integrable (fun w => N w ^ 2) ν := by
    apply hs2.mono' (hn.pow_const _).aestronglyMeasurable
    filter_upwards [hl] with w hw
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (N w))] using hw
  refine ⟨hN, (integral_mono_ae hN hs2 hl).trans_eq ?_⟩
  exact (integral_map hs.measurable.aemeasurable hme.aestronglyMeasurable).symm.trans
    (by rw [hs.map_eq])

#print axioms sample_second

end Paper2.Period
