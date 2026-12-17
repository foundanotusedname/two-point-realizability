import Pilot.Paper2Full.RadialBoundary

/-! A uniform origin in a physical box. The estimate applies to two
bounded test expectations which agree whenever the observation region fits. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {d : ℕ}

def uniformOrigin (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) : Measure (Space d) :=
  (volume (latticeBox A M))⁻¹ • (volume.restrict (latticeBox A M))

theorem uniformOrigin_probability (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hM : 0 < M) : IsProbabilityMeasure (uniformOrigin A M) := by
  have hdet := abs_pos.mpr ha.ne_zero
  refine ⟨?_⟩
  rw [uniformOrigin,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    latticeBox_volume A ha,ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem origin_integral (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) (f : Space d → ℝ) :
    (∫ y, f y ∂uniformOrigin A M) =
      (∫ y in latticeBox A M, f y) / (volume (latticeBox A M)).toReal := by
  rw [uniformOrigin,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

theorem origin_error (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {K : Set (Space d)} (hK : IsCompact K) {C : ℝ}
    (F G : ℕ → Space d → ℝ) (hf : ∀ M, Measurable (F M)) (hg : ∀ M, Measurable (G M))
    (hfb : ∀ M y, |F M y| ≤ C) (hgb : ∀ M y, |G M y| ≤ C)
    (hloc : ∀ M, ∀ y ∈ latticeBox A M, (∀ x ∈ K, x+y ∈ latticeBox A M) → F M y = G M y) :
    Tendsto (fun M => (∫ y, F M y ∂uniformOrigin A M) - (∫ y, G M y ∂uniformOrigin A M))
      atTop (𝓝 0) := by
  obtain ⟨S,hS,hlim⟩ := boundary_loss A ha hK
  have hl : Tendsto (fun M => 2*C * ((volume (latticeBox A M \ S M)).toReal /
      (volume (latticeBox A M)).toReal)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (2*C)
  refine squeeze_zero_norm (fun M => ?_) hl
  let B := latticeBox A M
  have hfin : volume B ≠ ∞ := by rw [show B = latticeBox A M from rfl,latticeBox_volume A ha]; exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hi : IntegrableOn (F M) B volume :=
    (integrable_const C).mono' (hf M).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hfb M y)
  have hj : IntegrableOn (G M) B volume :=
    (integrable_const C).mono' (hg M).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hgb M y)
  have he : (∫ y in B, F M y - G M y) = ∫ y in B \ S M, F M y - G M y := by
    rw [show B \ S M = B ∩ (S M)ᶜ from rfl,← setIntegral_indicator (hS M).1.compl]
    refine setIntegral_congr_fun (latticeBox_measurable A M) ?_
    intro y hy
    by_cases h : y ∈ S M
    · simp [h,hloc M y hy ((hS M).2.2 y h)]
    · simp [h]
  have hbound : ‖∫ y in B \ S M, F M y - G M y‖ ≤ 2*C * (volume (B \ S M)).toReal := by
    refine norm_setIntegral_le_of_norm_le_const (μ := volume) (C := 2*C) (f := fun y => F M y - G M y) ((measure_mono (diff_subset : B \ S M ⊆ B)).trans_lt
      (lt_top_iff_ne_top.mpr hfin)) ?_
    intro y _
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
    exact add_le_add (hfb M y) (hgb M y)
  rw [origin_integral,origin_integral,← sub_div]
  change ‖((∫ y in B, F M y) - (∫ y in B, G M y)) / (volume B).toReal‖ ≤ _
  rw [← integral_sub hi hj,he,norm_div,
    Real.norm_eq_abs (volume B).toReal,abs_of_nonneg ENNReal.toReal_nonneg,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hbound ENNReal.toReal_nonneg

#print axioms uniformOrigin_probability
#print axioms origin_integral
#print axioms origin_error
end Paper2.Selection
end
