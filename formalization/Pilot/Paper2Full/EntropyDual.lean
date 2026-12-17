import Pilot.Paper2Full.EntropyTruncate

/-! Relative entropy as a supremum of exponential tests. The reverse
inequality uses Fatou and remains valid for infinite relative entropy. -/
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 500000
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]

theorem clamp_meas {f : X → ℝ} (hf : Measurable f) (b : ℝ) :
    Measurable (fun x => clampRatio b (f x)) :=
  measurable_const.max (measurable_const.min hf)

theorem clamp_integrals (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : 1 ≤ b) : Integrable (fun x => log (clampRatio b (f x))) P ∧
      Integrable (fun x => clampRatio b (f x)) P := by
  have hm := clamp_meas hf b
  have hp : 0 < b := by linarith
  constructor
  · apply (integrable_const (μ:=P) (log b)).mono' hm.log.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_le]
    have h := clamp_bounds hb (f x)
    constructor
    · simpa only [one_div,log_inv] using log_le_log (one_div_pos.mpr hp) h.1
    · exact log_le_log (clamp_positive hb _) h.2
  · apply (integrable_const (μ:=P) b).mono' hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (clamp_positive hb _)]
    exact (clamp_bounds hb _).2

theorem truncated_integral (ha : P ≪ Q) {b : ℝ} (hb : 1 ≤ b) :
    (∫⁻ x, ENNReal.ofReal (dualValue b (P.rnDeriv Q x).toReal) ∂Q) =
      ENNReal.ofReal ((∫ x, log (clampRatio b (P.rnDeriv Q x).toReal) ∂P) -
        ((∫ x, clampRatio b (P.rnDeriv Q x).toReal ∂Q) - 1)) := by
  let f := fun x => clampRatio b (P.rnDeriv Q x).toReal
  have hm := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hi : Integrable (fun x => log (f x)) P := (clamp_integrals P hm hb).1
  have hj : Integrable f Q := (clamp_integrals Q hm hb).2
  have hr : Integrable (fun x => (P.rnDeriv Q x).toReal * log (f x)) Q :=
    (integrable_rnDeriv_smul_iff ha).mpr hi
  have he : (∫ x, (P.rnDeriv Q x).toReal * log (f x) ∂Q) = ∫ x, log (f x) ∂P :=
    integral_rnDeriv_smul ha
  have h1 : Integrable (fun x => f x - 1) Q := hj.sub (integrable_const (1:ℝ))
  have hh : Integrable (fun x => dualValue b (P.rnDeriv Q x).toReal) Q := hr.sub h1
  rw [← ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ fun _ => dual_nonneg hb _)]
  change ENNReal.ofReal (∫ x, (P.rnDeriv Q x).toReal * log (f x) - (f x - 1) ∂Q) = _
  rw [integral_sub hr h1,he,integral_sub hj (integrable_const _),integral_const,
    show Q.real Set.univ = 1 by simp,one_smul]

theorem entropy_dual_ac (ha : P ≪ Q) {c : ℝ≥0∞}
    (hh : ∀ f : X → ℝ, Measurable f → Integrable f P → Integrable (fun x => exp (f x)) Q →
      ENNReal.ofReal ((∫ x, f x ∂P) - ((∫ x, exp (f x) ∂Q) - 1)) ≤ c) : klDiv P Q ≤ c := by
  let F := fun (n : ℕ) (x : X) => ENNReal.ofReal (dualValue ((n:ℝ)+1) (P.rnDeriv Q x).toReal)
  have hm := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hF (n : ℕ) : Measurable (F n) :=
    (hm.mul (clamp_meas hm ((n:ℝ)+1)).log |>.sub
      ((clamp_meas hm ((n:ℝ)+1)).sub measurable_const)).ennreal_ofReal
  have hlim (x : X) : liminf (fun n => F n x) atTop = ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal) :=
    (ENNReal.tendsto_ofReal (dual_limit (r:=(P.rnDeriv Q x).toReal) ENNReal.toReal_nonneg)).liminf_eq
  have hle (n : ℕ) : (∫⁻ x, F n x ∂Q) ≤ c := by
    let b := (n:ℝ)+1
    have hb : 1 ≤ b := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have he : (fun x => exp (log (clampRatio b (P.rnDeriv Q x).toReal))) =
        (fun x => clampRatio b (P.rnDeriv Q x).toReal) :=
      funext fun x => exp_log (clamp_positive hb _)
    have hi := hh _ (clamp_meas hm b).log (clamp_integrals P hm hb).1
      (by rw [he]; exact (clamp_integrals Q hm hb).2)
    rw [he] at hi
    exact (truncated_integral ha hb).trans_le hi
  rw [klDiv_eq_lintegral_klFun,if_pos ha]
  have hh' := lintegral_liminf_le (μ:=Q) hF
  simp_rw [hlim] at hh'
  refine hh'.trans ?_
  rw [liminf_eq_iSup_iInf_of_nat]
  exact iSup_le fun n => iInf₂_le_of_le n le_rfl (hle n)

#print axioms clamp_meas
#print axioms clamp_integrals
#print axioms truncated_integral
#print axioms entropy_dual_ac
end Paper2.Rare
end
