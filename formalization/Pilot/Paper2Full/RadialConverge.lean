import Pilot.Paper2Full.RadialTietze

/-! Weak convergence of bounded tests continuous on common closed sets
whose exceptional probabilities can be made arbitrarily small. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {X : Type} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem convergence_on_closed_sets (P : ℕ → Measure X) (Q : Measure X)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (hw : ∀ f : X → ℝ, Continuous f → Tendsto (fun n => ∫ x, f x ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    {F : X → ℝ} (hf : Measurable F) {B : ℝ} (hF : ∀ x, |F x| ≤ B)
    (hs : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ K : Set X, IsClosed K ∧ Continuous (fun x : K => F x.val) ∧
      Q Kᶜ < δ ∧ ∀ n, P n Kᶜ < δ) :
    Tendsto (fun n => ∫ x, F x ∂P n) atTop (𝓝 (∫ x, F x ∂Q)) := by
  let C := |B|+1
  have hc : 0 < C := by unfold C; positivity
  have hb (x : X) : |F x| ≤ C := (hF x).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := (ε/3)/(2*C)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,hK,hk,hq,hp⟩ := hs (ENNReal.ofReal t) (ENNReal.ofReal_pos.mpr ht).ne'
  obtain ⟨G,hg,hgb,heq⟩ := extend_bounded_test hK hk hc.le hb
  have err (R : Measure X) [IsProbabilityMeasure R] (hr : R Kᶜ < ENNReal.ofReal t) :
      dist (∫ x, F x ∂(R)) (∫ x, G x ∂(R)) < ε/3 := by
    have hl : (R Kᶜ).toReal < t := by
      have hi := (ENNReal.toReal_lt_toReal (measure_ne_top R _) ENNReal.ofReal_ne_top).mpr hr
      rwa [ENNReal.toReal_ofReal ht.le] at hi
    refine lt_of_le_of_lt (expectation_change R hK.measurableSet hf hg.measurable hb hgb heq) ?_
    rw [mul_comm]
    exact (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hl
  filter_upwards [Metric.tendsto_nhds.mp (hw G hg) (ε/3) (by linarith)] with n hn
  have ha := err (P n) (hp n)
  have hb' := err Q hq
  rw [dist_comm] at hb'
  exact lt_of_le_of_lt (dist_triangle4 _ (∫ x, G x ∂P n) (∫ x, G x ∂Q) _) (by linarith)

#print axioms convergence_on_closed_sets
end Paper2.Selection
end
