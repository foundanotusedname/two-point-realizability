import Pilot.Paper2Full.RadialPotential
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The choices of length, height and activity can be made simultaneously
for every sufficiently large index, for any fixed separated distance set. -/
open Set Metric Filter Paper3.PoissonMarked
open scoped ContDiff Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 750000

theorem radial_sequence (d : ℕ) {D : Set ℝ} {b : ℝ} (hne : D.Nonempty) (hb : 0 < b)
    (hw : ∀ t ∈ D, b ≤ t) :
    ∀ᶠ j : ℕ in atTop, 0 < Real.exp ((j:ℝ)^2) ∧
    ∃ v : Space d → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ D → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ D ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      (∀ x, ‖x‖ ≤ b/3 → v x = 10*(j:ℝ)^2) ∧
      (∀ a c x y : Space d, dist a c ∈ D → dist x a ≤ (j:ℝ)⁻¹/10 → dist y c ≤ (j:ℝ)⁻¹/10 →
        v (x-y) = 0) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hε : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) := ht.inv_tendsto_atTop
  have hb' : 0 < b/3 := by positivity
  filter_upwards [ht.eventually (eventually_ge_atTop (b/3)),hε.eventually (gt_mem_nhds hb')] with j hj he
  have hj' : 0 < (j:ℝ) := hb'.trans_le hj
  obtain ⟨v,hc,hs,hbnd,hrad,hbad,hzero,hnear⟩ := smooth_potential d hne hb hw
    (inv_pos.mpr hj') he.le hj (sq_nonneg (j:ℝ))
  exact ⟨Real.exp_pos _,v,hc,hs,hbnd,hrad,hbad,hzero,hnear,
    fun _ _ _ _ ha hx hy => perturbation_zero (inv_pos.mpr hj').le hzero ha hx hy⟩

#print axioms radial_sequence
end Paper2.Selection
end
