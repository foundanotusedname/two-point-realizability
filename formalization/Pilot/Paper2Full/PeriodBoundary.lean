import Mathlib

/-!
# Boundary estimates in the independent-cell construction

Paper 2, lines 631–639. The measure on observation centers may be the
restriction of normalized Lebesgue measure to a boundary strip. Empty cell
slots are represented by zero partial counts. In dimension `d` use `2^d`
slots. Neither independence of partial counts nor a fourth moment is used.
-/

open MeasureTheory
open Finset hiding Icc
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1200000

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]

/-- An observation controlled by a constant and the square of a sum of
partial counts only uses the second moment of each individual count. -/
theorem partial_counts {n : ℕ} (N : Fin n → Ω → ℝ) (F : Ω → ℝ)
    {A C M : ℝ} (hC : 0 ≤ C)
    (hn : ∀ i, Integrable (fun ω => N i ω ^ 2) μ)
    (hm : ∀ i, (∫ ω, N i ω ^ 2 ∂μ) ≤ M)
    (hf : AEStronglyMeasurable F μ)
    (hbound : ∀ᵐ ω ∂μ, |F ω| ≤ A + C * (∑ i, N i ω) ^ 2) :
    Integrable F μ ∧ (∫ ω, |F ω| ∂μ) ≤ A + C * (n : ℝ) ^ 2 * M := by
  let H (ω : Ω) := A + C * ((n : ℝ) * ∑ i, N i ω ^ 2)
  have hi : Integrable H μ := (integrable_const A).add
    (((integrable_finset_sum (f := fun i ω => N i ω ^ 2) univ fun i _ => hn i).const_mul (n : ℝ)).const_mul C)
  have hle : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ H ω := by
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs]
    refine hω.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC))
    simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun i => N i ω)
  have hint := hi.mono' hf hle
  refine ⟨hint, (integral_mono_ae hint.abs hi (by simpa [Real.norm_eq_abs] using hle)).trans ?_⟩
  unfold H
  rw [integral_add (integrable_const A)
    (((integrable_finset_sum (f := fun i ω => N i ω ^ 2) univ fun i _ => hn i).const_mul (n : ℝ)).const_mul C),
    integral_const_mul, integral_const_mul, integral_finset_sum _ (fun i _ => hn i),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hs : (∑ i, ∫ ω, N i ω ^ 2 ∂μ) ≤ (n : ℝ) * M := by
    simpa using Finset.sum_le_sum (s := univ) (fun i _ => hm i)
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hC (Nat.cast_nonneg n))]

/-- Integrate the preceding estimate over the boundary strip. The bound
scales linearly with the strip's normalized volume. -/
theorem boundary_expectation {n : ℕ} (N : Y → Fin n → Ω → ℝ) (F : Y → Ω → ℝ)
    {A C M : ℝ} (hC : 0 ≤ C)
    (hn : ∀ y i, Integrable (fun ω => N y i ω ^ 2) μ)
    (hm : ∀ y i, (∫ ω, N y i ω ^ 2 ∂μ) ≤ M)
    (hf : Measurable F.uncurry)
    (hbound : ∀ y, ∀ᵐ ω ∂μ, |F y ω| ≤ A + C * (∑ i, N y i ω) ^ 2) :
    Integrable (fun ω => ∫ y, |F y ω| ∂ν) μ ∧
      (∫ ω, ∫ y, |F y ω| ∂ν ∂μ) ≤ ν.real Set.univ * (A + C * (n : ℝ) ^ 2 * M) := by
  let G (y : Y) (ω : Ω) := |F y ω|
  let D := A + C * (n : ℝ) ^ 2 * M
  have hG : Measurable G.uncurry := hf.abs
  have h (y : Y) : Integrable (F y) μ ∧ (∫ ω, G y ω ∂μ) ≤ D :=
    partial_counts (N y) (F y) hC (hn y) (hm y)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable (hbound y)
  have hint : Integrable G.uncurry (ν.prod μ) := by
    refine (integrable_prod_iff hG.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun y => (h y).1.abs), ?_⟩
    apply (integrable_const D).mono' (hG.aestronglyMeasurable.norm.integral_prod_right')
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Function.uncurry, G, Real.norm_eq_abs, abs_abs] using (h y).2
  refine ⟨hint.integral_prod_right, ?_⟩
  change (∫ ω, ∫ y, G y ω ∂ν ∂μ) ≤ _
  rw [← integral_integral_swap (f := G) hint]
  simpa only [integral_const, smul_eq_mul] using
    (integral_mono hint.integral_prod_left (integrable_const D) (fun y => (h y).2))

#print axioms partial_counts
#print axioms boundary_expectation

end Paper2.Period
