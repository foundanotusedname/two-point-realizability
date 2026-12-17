import Pilot.Paper2Full.CanonicalDeleteLaw

/-! Cancellation of the actual insertion energy at a uniformly tagged point.
The separate positive and negative sums need only be finite almost everywhere.
The remaining configuration contains the exterior and all unmarked points. -/
open MeasureTheory Real Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {E : Type} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ] {n : ℕ}
  {η : Measure E} {p q : E → E → ℝ≥0∞}

def deleteEnergy (p q : E → E → ℝ≥0∞) (a : E) (ξ : Measure E) : ℝ :=
  (∫⁻ b, p a b ∂ξ).toReal - (∫⁻ b, q a b ∂ξ).toReal

theorem filled_finite_ae (hp : Measurable (Function.uncurry p))
    (he : ∀ᵐ a ∂μ, (∫⁻ b, p a b ∂η) ≠ ∞) (hb : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, p a b ≠ ∞) (n : ℕ) :
    ∀ᵐ z ∂μ.prod (tuples μ n), (∫⁻ b, p z.1 b ∂fill η z.2) ≠ ∞ := by
  have hi (i : Fin n) : ∀ᵐ z ∂μ.prod (tuples μ n), p z.1 (z.2 i) ≠ ∞ := by
    have hm : Measurable (fun z : E × (Fin n → E) => p z.1 (z.2 i)) :=
      hp.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    apply (Measure.ae_prod_iff_ae_ae (hm (measurableSet_singleton ∞)).compl).mpr
    filter_upwards [hb] with a ha
    exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => μ) (i:=i)).eventually ha
  have hf : Measure.QuasiMeasurePreserving Prod.fst (μ.prod (tuples μ n)) μ :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hf.ae he,ae_all_iff.mpr hi] with z hz ha
  have hm : Measurable (p z.1) := hp.comp (measurable_const.prodMk measurable_id)
  simp only [fill,lintegral_add_measure,lintegral_finset_sum_measure,lintegral_dirac' _ hm]
  exact ENNReal.add_ne_top.mpr ⟨hz,ENNReal.sum_ne_top.mpr fun i _ => ha i⟩

theorem insertion_compensated (hp : Measurable (Function.uncurry p))
    (hq : Measurable (Function.uncurry q))
    (hep : ∀ᵐ a ∂μ, (∫⁻ b, p a b ∂η) ≠ ∞) (heq : ∀ᵐ a ∂μ, (∫⁻ b, q a b ∂η) ≠ ∞)
    (hbp : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, p a b ≠ ∞) (hbq : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, q a b ≠ ∞) (n : ℕ) :
    ∀ᵐ z ∂μ.prod (tuples μ n),
      insertion (Paper2.WindowGNZ.field p q η) (interaction p q) z.1 z.2 ≠ 0 ∧
      insertion (Paper2.WindowGNZ.field p q η) (interaction p q) z.1 z.2 ≠ ∞ ∧
      ENNReal.ofReal (exp (deleteEnergy p q z.1 (fill η z.2))) =
        (insertion (Paper2.WindowGNZ.field p q η) (interaction p q) z.1 z.2)⁻¹ := by
  filter_upwards [filled_finite_ae hp hep hbp n,filled_finite_ae hq heq hbq n] with z h1 h2
  rw [← field_split hp hq η n z.2 z.1]
  simp only [Paper2.WindowGNZ.field,factor,h1,h2,false_or,if_false]
  refine ⟨(ENNReal.ofReal_pos.mpr (exp_pos _)).ne',ENNReal.ofReal_ne_top,?_⟩
  unfold deleteEnergy
  rw [← ENNReal.ofReal_inv_of_pos (exp_pos _),← Real.exp_neg,neg_sub]

/-- Finite-volume compensated reduced Campbell identity. Specialize μ to
volume restricted to the window and η to the given exterior configuration. -/
theorem canonical_delete_factor [SFinite η] (hp : Measurable (Function.uncurry p))
    (hq : Measurable (Function.uncurry q)) (hsp : ∀ a b, p a b = p b a)
    (hsq : ∀ a b, q a b = q b a)
    (hep : ∀ᵐ a ∂μ, (∫⁻ b, p a b ∂η) ≠ ∞) (heq : ∀ᵐ a ∂μ, (∫⁻ b, q a b ∂η) ≠ ∞)
    (hbp : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, p a b ≠ ∞) (hbq : ∀ᵐ a ∂μ, ∀ᵐ b ∂μ, q a b ≠ ∞)
    (h0 : 0 < countZ μ (Paper2.WindowGNZ.field p q η) (interaction p q) (n+1))
    (ht : countZ μ (Paper2.WindowGNZ.field p q η) (interaction p q) (n+1) ≠ ∞)
    {F : E × Measure E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ∑ i, ENNReal.ofReal (exp (deleteEnergy p q (x i) (fill η (rest i x)))) *
      F (x i,fill η (rest i x)) ∂countLaw μ (Paper2.WindowGNZ.field p q η) (interaction p q) (n+1)) =
      ∫⁻ a, ∫⁻ ξ, F (a,ξ) ∂deleteSigma μ (Paper2.WindowGNZ.field p q η) (interaction p q) η n ∂μ := by
  have hu : Measurable (Paper2.WindowGNZ.field p q η) :=
    factor_meas.comp ((hp.lintegral_prod_right (ν:=η)).prodMk (hq.lintegral_prod_right (ν:=η)))
  have hK : Measurable (Function.uncurry (interaction p q)) := factor_meas.comp (hp.prodMk hq)
  have hs (a b : E) : interaction p q a b = interaction p q b a := by
    unfold interaction
    rw [hsp a b,hsq a b]
  exact fixed_delete_test η hu hK hs h0 ht
    (fun a y => ENNReal.ofReal (exp (deleteEnergy p q a (fill η y))))
    (insertion_compensated hp hq hep heq hbp hbq n) hF

#print axioms filled_finite_ae
#print axioms insertion_compensated
#print axioms canonical_delete_factor
end Paper2.Canonical
end
