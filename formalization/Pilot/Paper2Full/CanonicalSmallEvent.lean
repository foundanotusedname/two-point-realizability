import Pilot.Paper2Full.CanonicalStratumRatio
import Pilot.Paper2Full.CanonicalTrialBound

/-! When the iid trial has strictly negative pair energy, the conditional
probability of any event with only exponential weight is small above a
macroscopic count threshold. This estimate is on the exact ordered law. -/
open MeasureTheory Set Real Paper3.PoissonMarked Paper2.PairProcess Paper2.FiniteGNZ Paper2.Insertion Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1800000
variable {d : ℕ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem small_count_event (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    {s : Set (Space d)} (hb' : volume s < ∞) (hs0 : 0 < volume s)
    {C : ℝ} (hC : 0 < C) (hd : trial k ≤ ENNReal.ofReal C • volume.restrict s)
    (hp : Measurable p) (hq : Measurable q) (hep : ∀ x, p (-x) = p x) (heq : ∀ x, q (-x) = q x)
    (hip : (∫⁻ x, p x) ≠ ∞) (hiq : (∫⁻ x, q x) ≠ ∞)
    (η : Measure (Space d)) [SFinite η]
    (hA : (∫⁻ x in s, ∫⁻ y, p (x-y) ∂η) ≠ ∞) (hB : (∫⁻ x in s, ∫⁻ y, q (x-y) ∂η) ≠ ∞)
    {a b r L : ℝ} (ha : 0 < a) (hr : 0 < r) (hL : 0 ≤ L)
    (hmean : (∫ u, signedPotential p q u * targetKernel k u) = -a)
    (hex : (∫ x, (energySum p x η).toReal ∂trial k) ≤ b)
    (n : ℕ) (hN : r * (volume s).toReal ≤ n) (hN' : 1 ≤ (n:ℝ))
    (hlog : log (volume s).toReal + log C + L/r + b + log 4 ≤ a * (r*(volume s).toReal - 1)/2)
    (h0 : 0 < countZ (volume.restrict s) (field (diff p) (diff q) η) (interaction (diff p) (diff q)) n)
    (ht : countZ (volume.restrict s) (field (diff p) (diff q) η) (interaction (diff p) (diff q)) n ≠ ∞)
    (F : (Fin n → Space d) → ℝ≥0∞)
    (hF : ∀ᵐ x ∂tuples (volume.restrict s) n,
      weight (field (diff p) (diff q) η) (interaction (diff p) (diff q)) x * F x ≤
        ENNReal.ofReal (exp (L*(volume s).toReal))) :
    (∫⁻ x, F x ∂countLaw (volume.restrict s) (field (diff p) (diff q) η)
      (interaction (diff p) (diff q)) n) ≤ 1/4 := by
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hb'⟩
  have hv := ENNReal.toReal_pos hs0.ne' hb'.ne
  have htrial := count_trial_bound hs hc hn hm hb' hC hd hp hq hep heq hip hiq η hA hB n ht
  rw [hmean] at htrial
  have hz := stratum_ratio ha hr hL hv hC hN hN' hex hlog htrial
  have hh := ENNReal.ofReal_le_ofReal hz
  rw [ENNReal.ofReal_toReal ht,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_pow hv.le,ENNReal.ofReal_toReal hb'.ne] at hh
  have hu : Measurable (field (diff p) (diff q) η) :=
    factor_meas.comp (((diff_meas hp).lintegral_prod_right (ν:=η)).prodMk
      ((diff_meas hq).lintegral_prod_right (ν:=η)))
  have hw : Measurable (Function.uncurry (interaction (diff p) (diff q))) :=
    factor_meas.comp ((diff_meas hp).prodMk (diff_meas hq))
  refine count_test_upper hu hw h0 ht F hF ?_
  rw [Measure.restrict_apply_univ]
  norm_num at hh
  exact hh

#print axioms small_count_event
end Paper2.Canonical
end
