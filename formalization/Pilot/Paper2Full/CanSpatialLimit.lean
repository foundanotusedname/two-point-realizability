import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A vanishing mean-square estimate along windows with diverging volumes
implies convergence in measure and a common deterministic subsequence. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem spatial_in_measure {X : ℕ → Ω → ℝ} {a C : ℝ} {m : ℕ → ℝ}
    (hm : Tendsto m atTop atTop)
    (hb : ∀ᶠ n in atTop, Integrable (fun ω => (X n ω - a)^2) P ∧
      (∫ ω, (X n ω - a)^2 ∂P) ≤ C / m n) :
    TendstoInMeasure P X atTop (fun _ => a) := by
  intro ε hε
  let A := fun n => {ω | ε ≤ dist (X n ω) a}
  have hl : Tendsto (fun n => (C / m n) / ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using
      ((tendsto_const_nhds (x:=C)).div_atTop hm).div_const (ε^2)
  have hr : Tendsto (fun n => P.real (A n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hb] with n hn
    have hs : A n ⊆ {ω | ε^2 ≤ (X n ω - a)^2} := by
      intro ω hω
      change ε ≤ dist (X n ω) a at hω
      rw [Real.dist_eq] at hω
      exact (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs _)
    have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hn.1 (ε^2)
    rw [le_div_iff₀ (sq_pos_of_pos hε),mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (sq_nonneg ε)).trans (ht.trans hn.2)
  have h := ENNReal.tendsto_ofReal hr
  simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P _),
    ENNReal.ofReal_zero,A] using h

#print axioms spatial_in_measure
end Paper2.Canonical
end
