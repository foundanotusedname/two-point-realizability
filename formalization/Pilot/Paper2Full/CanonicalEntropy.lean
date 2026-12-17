import Pilot.Paper2Full.CanonicalStratumRatio

/-! A linear rate eventually dominates the entropy term, with all
constants fixed before the volume tends to infinity. -/
open Real Filter
noncomputable section
namespace Paper2.Canonical

theorem eventual_ratio {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (C b L : ℝ) :
    ∀ᶠ V : ℝ in atTop, 1 ≤ r*V ∧
      log V + log C + L/r + b + log 4 ≤ a * (r*V - 1)/2 := by
  let c := a*r/4
  have hc : 0 < c := by unfold c; positivity
  let D := log C + L/r + b + log 4 - log c + a/2
  filter_upwards [eventually_ge_atTop (1/r),eventually_ge_atTop (D/c)] with V hv hd
  have hrv := (div_le_iff₀ hr).mp hv
  have hp : 0 < V := lt_of_lt_of_le (by positivity : 0 < 1/r) hv
  have hx := (div_le_iff₀ hc).mp hd
  have hh := log_le_sub_one_of_pos (mul_pos hc hp)
  rw [Real.log_mul hc.ne' hp.ne'] at hh
  refine ⟨by linarith,?_⟩
  unfold D at hx
  change log c + log V ≤ a*r/4 * V - 1 at hh
  change _ ≤ V*(a*r/4) at hx
  linarith

#print axioms eventual_ratio
end Paper2.Canonical
end
