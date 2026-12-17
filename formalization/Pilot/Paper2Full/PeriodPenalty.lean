import Pilot.Paper2Full.RadialTemplate

/-! Derive the core penalty and choose a diverging family of interaction indices. -/
open Set Metric Filter Topology Paper2.Selection Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 1800000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]
  {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

theorem eventually_core_penalty (hv : generic V) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop, ∀ v : Space d → ℝ,
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) →
      ∀ x, ‖x‖ ≤ b/3 → v x = 10*(j:ℝ)^2 := by
  obtain ⟨hne,b,hb,hD⟩ := distance_table hv
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb' : 0 < b/3 := by positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (b/3)),
    ht.inv_tendsto_atTop.eventually (gt_mem_nhds hb')] with j hj hi
  change (j:ℝ)⁻¹ < b/3 at hi
  intro v hw x hx
  refine hw x (hx.trans hj) ?_
  by_contra! he
  obtain ⟨t,ht',h⟩ := (infDist_lt_iff hne).mp he
  rw [Real.dist_eq] at h
  have h1 := (abs_lt.mp h).1
  linarith [hD t ht']

omit [Nonempty (Fin d)] [Nonempty (Fin m)] in
theorem select_penalty_indices {C : ℕ → ℝ → Prop} {Good : ℕ → Prop}
    (hgood : ∀ᶠ j : ℕ in atTop, Good j)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, C j ε) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ k, Good (a k) ∧ C (a k) ((k:ℝ)+1)⁻¹ := by
  have he (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ Good n ∧ C n ((k:ℝ)+1)⁻¹ := by
    exact ((eventually_ge_atTop k).and (hgood.and (hc _ (by positivity)))).exists
  choose a hka hk using he
  exact ⟨a,tendsto_atTop_mono hka tendsto_id,hk⟩

omit [Nonempty (Fin d)] [Nonempty (Fin m)] in
theorem eventual_intensity_lower {ρ : ℝ} {R : ℕ → ℝ}
    (h : ∀ k : ℕ, ρ - ((k:ℝ)+1)⁻¹ ≤ R k) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ρ - ε ≤ R k := by
  intro ε hε
  have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    exact fun k => le_add_of_nonneg_right zero_le_one
  filter_upwards [ht.inv_tendsto_atTop.eventually (gt_mem_nhds hε)] with k hk
  change ((k:ℝ)+1)⁻¹ < ε at hk
  exact (sub_le_sub_left hk.le ρ).trans (h k)

#print axioms eventually_core_penalty
#print axioms select_penalty_indices
#print axioms eventual_intensity_lower
end Paper2.Period
