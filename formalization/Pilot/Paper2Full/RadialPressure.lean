import Pilot.Paper2Full.RadialBallPressure

/-! Logarithmic pressure bound at the chosen height. The window measure
is the restricted Euclidean volume and the normalizer is the full series. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1250000
variable {d n : ℕ} {D : Set ℝ} {b ε R : ℝ}

theorem pressure_log {Z a : ℝ≥0∞} {H : ℝ} (ht : Z ≠ ∞) (ha : 0 < a) (hat : a ≠ ∞)
    (hb : (ENNReal.ofReal (exp H) * a)^n ≤ Z) :
    (n:ℝ) * (H + log a.toReal) ≤ log Z.toReal := by
  have hp := ENNReal.toReal_pos ha.ne' hat
  have he := ENNReal.toReal_mono ht hb
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos H).le] at he
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_mul (exp_pos H).ne' hp.ne',Real.log_exp] at hl
  exact hl

theorem pressure_bound {s : Set (Space d)} (hs : volume s ≠ ∞) (hs' : 0 < volume s)
    (he : 0 < ε) (heb : ε ≤ b/3) (hb : 0 < b) (hw : ∀ t ∈ D, b ≤ t)
    {c : Fin n → Space d} (hc : ∀ i j, i ≠ j → dist (c i) (c j) ∈ D)
    (hsub : ∀ i, ball (c i) (ε/10) ⊆ s) {v : Space d → ℝ}
    (hz : ∀ x, R+1 ≤ ‖x‖ ∨ infDist ‖x‖ D ≤ ε/3 → v x = 0) (H : ℝ) :
    let K := interaction (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)
    let Z := partition (volume.restrict s) (ENNReal.ofReal (exp H)) (fun _ => 1) K
    0 < Z ∧ Z ≠ ∞ ∧
      ((n:ℝ)/(volume s).toReal) * (H + log (volume (ball (0 : Space d) (ε/10))).toReal) ≤
        log Z.toReal / (volume s).toReal := by
  intro K Z
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hs⟩
  have hk (x y : Space d) : K x y ≤ 1 := by
    simp only [K,interaction,factor,ENNReal.ofReal_ne_top,ENNReal.zero_ne_top,false_or,if_false,
      ENNReal.toReal_zero,zero_sub]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have ht : Z ≠ ∞ := partition_ne_top _ ENNReal.ofReal_ne_top (fun _ => le_rfl) hk
  refine ⟨partition_pos _ _ _ _,ht,?_⟩
  have hl := pressure_log ht (Metric.measure_ball_pos volume (0 : Space d) (by positivity : 0 < ε/10))
    (show volume (ball (0 : Space d) (ε/10)) < ∞ from measure_ball_lt_top).ne (ball_partition hs he heb hb hw hc hsub hz (ENNReal.ofReal (exp H)))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl (ENNReal.toReal_pos hs'.ne' hs).le

#print axioms pressure_log
#print axioms pressure_bound
end Paper2.Selection
end
