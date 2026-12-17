import Pilot.Paper2Full.WindowTilt
import Pilot.Paper2Full.WindowRate
import Pilot.Paper2Full.RateReal

/-! Real-valued exponential tests for the Campbell identity. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1400000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {z : ℝ}
  {p q : Space d → ℝ≥0∞} {ρ t : ℝ} {g f : Space d → ℝ}

theorem tilt_meas (hf : Measurable f) (t : ℝ) : Measurable (tilt f t) := by
  have hm : Measurable (total f) := Measure.measurable_lintegral hf.ennreal_ofReal
  exact (measurable_const.mul hm.ennreal_toReal).neg.exp.ennreal_ofReal

theorem tilt_le (f : Space d → ℝ) (ht : 0 < t) (ξ : Measure (Space d)) : tilt f t ξ ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le ENNReal.toReal_nonneg))

theorem tilt_average_meas (h : IsPair P Z ρ g) (hp : Measurable p) (hq : Measurable q)
    (hf : Measurable f) (t z : ℝ) :
    Measurable (fun a => ∫⁻ ω, tilt f t (Z ω) * rate p q z a (Z ω) ∂P) := by
  obtain ⟨V,hV,eV⟩ := field_version (diff_meas hp) (diff_meas hq)
  have hm : Measurable (fun x : Space d × Ω => tilt f t (Z x.2) * (ENNReal.ofReal z * V (Z x.2,x.1))) :=
    ((tilt_meas hf t).comp (h.measurable.comp measurable_snd)).mul
      (measurable_const.mul (hV.comp ((h.measurable.comp measurable_snd).prodMk measurable_fst)))
  have he : (fun a => ∫⁻ ω, tilt f t (Z ω) * rate p q z a (Z ω) ∂P) =
      fun a => ∫⁻ ω, tilt f t (Z ω) * (ENNReal.ofReal z * V (Z ω,a)) ∂P := by
    funext a
    apply lintegral_congr_ae
    filter_upwards [h.locallyFinite] with ω hω
    rw [eV _ hω]
    rfl
  rw [he]
  exact hm.lintegral_prod_right' (ν:=P)

theorem tilt_real (h : IsPair P Z ρ g) (hs : MeasurableSet s)
    (hp : Measurable p) (hq : Measurable q) (hsp : ∀ x, p (-x) = p x) (hsq : ∀ x, q (-x) = q x)
    (hd : Resamples P Z s (volume.restrict s) (ENNReal.ofReal z)
      (field (diff p) (diff q)) (interaction (diff p) (diff q)))
    (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ a, 0 ≤ f a)
    (hfs : ∀ a ∉ s, f a = 0) (ht : 0 < t) :
    (∫ ω, shot Z f ω * exp (-(t*shot Z f ω)) ∂P) =
    ∫ a in s, f a * exp (-(t*f a)) * (∫ ω, exp (-(t*shot Z f ω)) * (rate p q z a (Z ω)).toReal ∂P) := by
  let X := fun ω => total f (Z ω) * tilt f t (Z ω)
  let Y := fun a ω => tilt f t (Z ω) * rate p q z a (Z ω)
  let W := fun a => (ENNReal.ofReal (f a) * ENNReal.ofReal (exp (-(t*f a)))) * (∫⁻ ω, Y a ω ∂P)
  have he : (∫⁻ ω, X ω ∂P) = ∫⁻ a in s, W a :=
    tilt_test h.measurable h.locallyFinite hs (diff_meas hp) (diff_meas hq) (diff_symm hsp)
      (diff_symm hsq) hd hf hc hn hfs t
  have hx : Measurable X := ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp
    h.measurable).mul ((tilt_meas hf.measurable t).comp h.measurable)
  have hy (a : Space d) : Measurable (Y a) := ((tilt_meas hf.measurable t).comp h.measurable).mul
    ((rate_meas hp hq z a).comp h.measurable)
  have hw : Measurable W := (hf.measurable.ennreal_ofReal.mul
    (measurable_const.mul hf.measurable).neg.exp.ennreal_ofReal).mul
    (tilt_average_meas h hp hq hf.measurable t z)
  have hfin : (∫⁻ ω, X ω ∂P) ≠ ∞ := by
    have hi : (∫⁻ ω, total f (Z ω) ∂P) ≠ ∞ := by
      unfold total
      rw [first_test h.measurable h.first hf.measurable.ennreal_ofReal]
      exact ENNReal.mul_ne_top (total_finite hf hc hn (inferInstance : IsLocallyFiniteMeasure volume))
        ENNReal.ofReal_ne_top
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono ?_) hi.lt_top)
    intro ω
    exact (mul_le_mul_left' (tilt_le f ht (Z ω)) (total f (Z ω))).trans_eq (mul_one _)
  have hfin' := he.symm.trans_ne hfin
  have h0 := mean_rate h.measurable h.locallyFinite hs h.first (diff_meas hp) (diff_meas hq)
    (diff_symm hsp) (diff_symm hsq) hd
  have hr : (∫ ω, (X ω).toReal ∂P) = ∫ a in s, (W a).toReal := by
    rw [integral_toReal hx.aemeasurable (ae_lt_top' hx.aemeasurable hfin),
      integral_toReal hw.aemeasurable (ae_lt_top' hw.aemeasurable hfin'),he]
  refine Eq.trans ?_ (hr.trans ?_)
  · apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      simp only [X,tilt,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,total,shot]
  · apply integral_congr_ae
    filter_upwards [h0] with a ha
    have hi : (∫⁻ ω, Y a ω ∂P) ≠ ∞ := by
      have hle : (∫⁻ ω, Y a ω ∂P) ≤ ∫⁻ ω, rate p q z a (Z ω) ∂P := by
        apply lintegral_mono
        intro ω
        exact (mul_le_mul_right' (tilt_le f ht (Z ω)) (rate p q z a (Z ω))).trans_eq (one_mul _)
      exact ne_of_lt (hle.trans_lt (ha.trans_ne ENNReal.ofReal_ne_top).lt_top)
    have hu := integral_toReal (hy a).aemeasurable (ae_lt_top' (hy a).aemeasurable hi)
    unfold W
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hn a),
      ENNReal.toReal_ofReal (exp_pos _).le,← hu]
    simp only [Y,tilt,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,total,shot]

#print axioms tilt_meas
#print axioms tilt_le
#print axioms tilt_average_meas
#print axioms tilt_real
end Paper2.WindowGNZ
end
