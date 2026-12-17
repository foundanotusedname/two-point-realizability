import Pilot.Paper2Full.PeriodBoundary

/-!
# Integrable envelopes for tests of an array with a random motif size

Only the bounding counts on fixed sample spaces must be jointly measurable.
The test of the actual array needs integrability in the phase for each
sample, which follows from finite windows. A single envelope controls all
tests satisfying the same growth estimate.
-/

open MeasureTheory Filter
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1600000

variable {Y Ω ι κ : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]

theorem envelope_bound {n : ℕ} (N : Y → Fin n → Ω → ℝ)
    {A C M : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hN : ∀ i, Measurable (fun p : Y × Ω => N p.1 i p.2))
    (hn : ∀ y i, Integrable (fun w => N y i w ^ 2) μ)
    (hm : ∀ y i, (∫ w, N y i w ^ 2 ∂μ) ≤ M) :
    ∃ B : Ω → ℝ, Integrable B μ ∧ (∀ w, 0 ≤ B w) ∧
      (∫ w, B w ∂μ) ≤ ν.real Set.univ * (A + C * (n : ℝ)^2 * M) ∧
      ∀ᵐ w ∂μ, ∀ F : Y → ℝ, Integrable F ν →
        (∀ y, |F y| ≤ A + C * (∑ t, N y t w)^2) → |∫ y, F y ∂ν| ≤ B w := by
  let G := fun (y : Y) (w : Ω) => A + C * (∑ t, N y t w)^2
  have hg (y : Y) (w : Ω) : 0 ≤ G y w := by unfold G; positivity
  have hmeas : Measurable G.uncurry := by
    exact measurable_const.add (measurable_const.mul
      ((Finset.measurable_sum _ (fun t _ => hN t)).pow_const 2))
  let D := A + C * (n : ℝ)^2 * M
  have h (y : Y) : Integrable (G y) μ ∧ (∫ w, |G y w| ∂μ) ≤ D :=
    partial_counts (A := A) (N y) (G y) hC (hn y) (hm y)
      (hmeas.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall (fun w => (abs_of_nonneg (hg y w)).le))
  have hint : Integrable G.uncurry (ν.prod μ) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun y => (h y).1), ?_⟩
    apply (integrable_const D).mono' hmeas.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Function.uncurry, Real.norm_eq_abs] using (h y).2
  refine ⟨fun w => ∫ y, G y w ∂ν, hint.integral_prod_right,
    fun w => integral_nonneg (fun y => hg y w), ?_, ?_⟩
  · rw [← integral_integral_swap (f := G) hint]
    have he (y : Y) : (∫ w, G y w ∂μ) ≤ D := by
      simpa only [abs_of_nonneg (hg y _)] using (h y).2
    simpa only [integral_const, smul_eq_mul] using
      (integral_mono hint.integral_prod_left (integrable_const D) he)
  · filter_upwards [hint.prod_left_ae] with w hw
    intro F hF hle
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm F).trans (integral_mono hF.norm hw
      (fun y => by simpa only [Real.norm_eq_abs] using hle y))

omit [IsProbabilityMeasure μ] in
/-- Averaging across cells costs no extra factor in the first moment. -/
theorem average_envelopes [Fintype κ] [Nonempty κ] {D : ℝ}
    (E : κ → Ω → ι → ℝ)
    (hb : ∀ c, ∃ B : Ω → ℝ, Integrable B μ ∧ (∀ w, 0 ≤ B w) ∧
      (∫ w, B w ∂μ) ≤ D ∧ ∀ᵐ w ∂μ, ∀ i, |E c w i| ≤ B w) :
    ∃ B : Ω → ℝ, Integrable B μ ∧ (∀ w, 0 ≤ B w) ∧
      (∫ w, B w ∂μ) ≤ D ∧ ∀ᵐ w ∂μ, ∀ i,
        |(∑ c, E c w i) / (Fintype.card κ : ℝ)| ≤ B w := by
  classical
  choose B hi hn hbound hdom using hb
  have hcard : 0 < (Fintype.card κ : ℝ) := by positivity
  refine ⟨fun w => (∑ c, B c w) / (Fintype.card κ : ℝ),
    (integrable_finset_sum (f := B) _ (fun c _ => hi c)).div_const _,
    fun w => div_nonneg (Finset.sum_nonneg fun c _ => hn c w) hcard.le, ?_, ?_⟩
  · rw [integral_div, integral_finset_sum _ (fun c _ => hi c)]
    apply (div_le_iff₀ hcard).mpr
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm D] using
      (Finset.sum_le_sum (s := Finset.univ) (fun c _ => hbound c))
  · filter_upwards [ae_all_iff.mpr hdom] with w hw
    intro i
    rw [abs_div, abs_of_pos hcard]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun c _ => hw c i))) hcard.le

#print axioms envelope_bound
#print axioms average_envelopes

end Paper2.Period
