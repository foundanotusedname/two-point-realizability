import Pilot.Paper2Full.RadialTemplate

/-! A single short-distance penalty radius works for all sufficiently
large indices and every potential with the specified forbidden band. -/
open Set Metric Filter Paper2.Period Paper3.PoissonMarked
open scoped Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1500000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem eventual_core_penalty {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j : ℕ in atTop, ∀ v : Space d → ℝ,
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) →
      ∀ a : Space d, ∀ x ∈ ball a r, ∀ y ∈ ball a r, v (x-y) = 10*(j:ℝ)^2 := by
  obtain ⟨hne,b,hb,hgap⟩ := distance_table hv
  have hlarge : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := hlarge.inv_tendsto_atTop
  refine ⟨b/6,by positivity,?_⟩
  filter_upwards [hlarge.eventually (eventually_ge_atTop (b/3)),
    hsmall.eventually (gt_mem_nhds (show 0 < b/3 by positivity))] with j hj hj'
  change (j:ℝ)⁻¹ < b/3 at hj'
  intro v hv' a x hx y hy
  have hxy : ‖x-y‖ ≤ b/3 := by
    rw [← dist_eq_norm]
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    linarith [dist_triangle_right x y a]
  apply hv' _ (hxy.trans hj)
  apply (le_infDist hne).mpr
  intro t ht
  rw [Real.dist_eq]
  exact le_trans (by linarith [hgap t ht] : (j:ℝ)⁻¹ ≤ -(‖x-y‖ - t)) (neg_le_abs _)

#print axioms eventual_core_penalty
end Paper2.Selection
end
