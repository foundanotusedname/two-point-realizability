import Pilot.Paper2Full.CanonicalAtomic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A deterministic energy threshold found by dominated convergence.
Only the clipped positive part is integrable a priori. -/
open MeasureTheory Set Filter Paper3.PoissonMarked
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1500000
variable {d : ℕ} {p : Space d → ℝ≥0∞}

def scaledCost (p : Space d → ℝ≥0∞) (M : ℝ) (x : Space d) : ℝ :=
  min ((p x).toReal / M) 1

theorem scaledCost_meas (hp : Measurable p) (M : ℝ) : Measurable (scaledCost p M) :=
  (hp.ennreal_toReal.div_const M).min measurable_const

theorem scaledCost_nonneg {M : ℝ} (hM : 0 < M) (x : Space d) : 0 ≤ scaledCost p M x :=
  le_min (div_nonneg ENNReal.toReal_nonneg hM.le) zero_le_one

theorem threshold_exists (hp : Measurable p) (hi : (∫⁻ x, min (p x) 1) ≠ ∞) (ρ : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ Integrable (scaledCost p M) volume ∧
      ρ * (∫ u, scaledCost p M u) < 1/2 := by
  let b := fun x => (min (p x) 1).toReal
  have hb : Integrable b volume := by
    exact integrable_toReal_of_lintegral_ne_top (hp.min measurable_const).aemeasurable hi
  let m := fun n : ℕ => (n:ℝ)+1
  have hm (n : ℕ) : 1 ≤ m n := by unfold m; simp
  have hm' (n : ℕ) : 0 < m n := lt_of_lt_of_le zero_lt_one (hm n)
  have hd (n : ℕ) (x : Space d) : ‖scaledCost p (m n) x‖ ≤ b x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (scaledCost_nonneg (hm' n) x)]
    unfold b scaledCost
    by_cases hx : p x ≤ 1
    · rw [min_eq_left hx]
      exact (min_le_left _ _).trans (div_le_self ENNReal.toReal_nonneg (hm n))
    · rw [min_eq_right (le_of_not_ge hx),ENNReal.toReal_one]
      exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ u, scaledCost p (m n) u) atTop (𝓝 0) := by
    have ht : Tendsto m atTop atTop := tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (fun n => by unfold m; linarith) tendsto_natCast_atTop_atTop
    have he : ∀ᵐ u ∂volume, Tendsto (fun n => scaledCost p (m n) u) atTop (𝓝 (0:ℝ)) := by
      apply ae_of_all
      intro u
      have hu := ((tendsto_const_nhds (x:=(p u).toReal)).div_atTop ht).min
        (tendsto_const_nhds (x:=(1:ℝ)))
      simpa only [scaledCost,min_eq_left zero_le_one] using hu
    have hc := tendsto_integral_of_dominated_convergence b
      (fun n => (scaledCost_meas hp (m n)).aestronglyMeasurable)
      hb (fun n => ae_of_all _ (hd n)) he
    simpa only [integral_zero] using hc
  have hh : Tendsto (fun n => ρ * (∫ u, scaledCost p (m n) u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul ρ
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  exact ⟨m n,hm n,hb.mono' (scaledCost_meas hp _).aestronglyMeasurable
    (ae_of_all _ (hd n)),hn⟩

#print axioms scaledCost_meas
#print axioms scaledCost_nonneg
#print axioms threshold_exists
end Paper2.Canonical
end
