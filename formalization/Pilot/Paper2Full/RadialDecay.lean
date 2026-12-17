import Pilot.Paper2Full.RadialForbidden
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform finite-box estimate over all interaction indices, with no
relation required between window volume and repulsion height. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ Real Filter
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1400000
variable {d : ℕ}

theorem suppress_limit : Tendsto (fun j : ℕ => ENNReal.ofReal (exp (-8*(j:ℝ)^2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun j : ℕ => -8*(j:ℝ)^2) atTop atBot :=
    (tendsto_neg_const_mul_pow_atTop (by decide : (2:ℕ) ≠ 0) (by norm_num : (-8:ℝ) < 0)).comp ht
  have hl := Real.tendsto_exp_atBot.comp hn
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp hl

theorem forbidden_pair_limit (μ : ℕ → Measure (Space d)) [∀ n, IsFiniteMeasure (μ n)]
    {D : Set ℝ} {v : ℕ → Space d → ℝ}
    (hv : ∀ᶠ j in atTop, Continuous (v j) ∧ (∀ x y, ‖x‖ = ‖y‖ → v j x = v j y) ∧
      ∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ D → v j x = 10*(j:ℝ)^2)
    {F : ℕ → (Fin 2 → Space d) → ℝ≥0∞} (hF : ∀ n, Measurable (F n))
    {B : ℝ≥0∞} (hb : B ≠ ∞) (hi : ∀ n, (∫⁻ x, F n x ∂tuples (μ n) 2) ≤ B)
    {δ R : ℝ} (hd : 0 < δ)
    (hs : ∀ n x, F n x ≠ 0 → ‖x 0 - x 1‖ ≤ R ∧ δ ≤ infDist ‖x 0 - x 1‖ D) :
    Tendsto (fun j : ℕ => ∫⁻ x, ordered 2 x.1 (F j) x.2
      ∂law (μ j) (ENNReal.ofReal (exp ((j:ℝ)^2))) (fun _ => 1) (repulsion (v j))) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun j : ℕ => ENNReal.ofReal (exp (-8*(j:ℝ)^2)) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const suppress_limit (Or.inr hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hv,ht.eventually (eventually_ge_atTop R),ht.inv_tendsto_atTop.eventually (gt_mem_nhds hd)]
    with j hj hR he
  refine (forbidden_pair_bound (μ j) hj.1 hj.2.1 (sq_nonneg (j:ℝ)) (hF j) ?_).trans
    (mul_le_mul' le_rfl (hi j))
  intro x hx
  exact hj.2.2 _ ((hs j x hx).1.trans hR) (he.le.trans (hs j x hx).2)

#print axioms suppress_limit
#print axioms forbidden_pair_limit
end Paper2.Selection
end
