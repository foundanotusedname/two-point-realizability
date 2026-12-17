import Pilot.Paper2Full.SaturationLocal

/-! Averages over translated cubes. Both windows sit inside one larger cube,
so the integral difference is controlled by two equal volume deficits. -/
open Set MeasureTheory Metric Filter Matrix
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1400000
variable {d : ℕ} {f : (Fin d → ℝ) → ℝ} {M : ℝ}

theorem real_closed_volume (b : Fin d → ℝ) {R : ℝ} (hr : 0 ≤ R) :
    volume.real (closedBall b R) = (2*R)^d := by
  rw [measureReal_def,Real.volume_pi_closedBall b hr,Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

theorem spatial_abs (n : ℕ) (hf : ∀ x, |f x| ≤ M) : |spatial f n| ≤ M := by
  have hr := radius_pos n
  rw [spatial,abs_div,abs_of_pos (by positivity : 0 < (2 * radius n)^d),
    div_le_iff₀ (by positivity),← Real.norm_eq_abs]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f)
    (isCompact_closedBall (0 : Fin d → ℝ) (radius n)).measure_lt_top
    (fun x _ => (Real.norm_eq_abs _).trans_le (hf x))
  rw [real_closed_volume _ hr.le] at h
  exact h

theorem translated_spatial (hf : Measurable f) (hb : ∀ x, |f x| ≤ M)
    (v : Fin d → ℝ) :
    Tendsto (fun n => spatial (fun x => f (v+x)) n - spatial f n) atTop (𝓝 0) := by
  have he := (enlargement_limit d 1 ‖v‖).sub (tendsto_const_nhds (x := (1:ℝ)))
  have ht := he.const_mul (2*M)
  simp only [one_mul,sub_self,mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  have hr := radius_pos n
  have hr' := add_nonneg hr.le (norm_nonneg v)
  let S := closedBall (0 : Fin d → ℝ) (radius n + ‖v‖)
  have hS : volume S < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hi : IntegrableOn f S volume := Measure.integrableOn_of_bounded hS.ne
    hf.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  have ha (a : Fin d → ℝ) (ha : ‖a‖ ≤ ‖v‖) :
      |(∫ x in S, f x) - ∫ x in closedBall a (radius n), f x| ≤
        M * ((2 * (radius n + ‖v‖))^d - (2 * radius n)^d) := by
    have hs : closedBall a (radius n) ⊆ S := by
      intro x hx
      exact (dist_triangle x a 0).trans (add_le_add (mem_closedBall.mp hx)
        ((dist_zero_right a).trans_le ha))
    rw [← integral_diff measurableSet_closedBall hi hs,← Real.norm_eq_abs]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f)
      (lt_of_le_of_lt (measure_mono (diff_subset (t := closedBall a (radius n)))) hS)
      (fun x _ => (Real.norm_eq_abs _).trans_le (hb x))
    rw [measureReal_diff hs measurableSet_closedBall hS.ne,real_closed_volume _ hr.le] at h
    simpa only [S,real_closed_volume _ hr'] using h
  have hh : (v + ·) '' cube d n = closedBall v (radius n) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using
        (show dist x 0 ≤ radius n from hx)
    · intro hy
      exact ⟨y-v,by simpa only [cube,mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hy,
        by change v + (y - v) = y; abel⟩
  have htr := (measurePreserving_add_left volume v).setIntegral_image_emb
    (MeasurableEquiv.addLeft v).measurableEmbedding f (cube d n)
  rw [hh] at htr
  have h0 := ha 0 (by simp)
  have h1 := ha v le_rfl
  rw [Real.norm_eq_abs,spatial,spatial,← htr,cube,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (2*radius n)^d),div_le_iff₀ (by positivity)]
  have h2 := abs_sub_le (∫ x in closedBall v (radius n), f x) (∫ x in S, f x)
    (∫ x in closedBall 0 (radius n), f x)
  rw [abs_sub_comm (∫ x in closedBall v (radius n), f x) (∫ x in S, f x)] at h2
  rw [mul_assoc (2*M),sub_mul,div_mul_cancel₀ _ (by positivity : (2*radius n)^d ≠ 0),one_mul]
  linarith

#print axioms real_closed_volume
#print axioms spatial_abs
#print axioms translated_spatial
end Paper2.Saturation
end
