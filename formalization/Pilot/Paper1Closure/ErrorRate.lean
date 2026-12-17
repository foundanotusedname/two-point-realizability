import Pilot.Paper1Closure.Window
import Mathlib.Data.Real.Sqrt

/-! The literal absolute-sum error bound of the paper. The numerical
convergence statement uses the published choice of remainder fraction. -/
open Filter Topology Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {C : Grid d → ℝ}

def delta (C : Grid d → ℝ) (n : ℕ) := boundaryLoss C n + 1/(3*(n:ℝ))

def error (φ : ℝ) (C : Grid d → ℝ) (n : ℕ) (η : ℝ) :=
  let α := min φ (1-φ)
  let v := φ * (1-φ)
  let L := ∑' z, |C z|
  3*boundaryLoss C n + 4/α * Real.sqrt (L*delta C n) + delta C n +
    2*Real.sqrt (delta C n/(n:ℝ)^d) + 1/(3*(n:ℝ)) + η*(2*v+L)

theorem delta_nonneg (C : Grid d → ℝ) (n : ℕ) : 0 ≤ delta C n :=
  add_nonneg (loss_nonneg C n) (by positivity)

theorem third_limit : Tendsto (fun n : ℕ => (1:ℝ)/(3*n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((1:ℝ)/3)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [div_div] using h

theorem delta_limit (hc : Summable C) : Tendsto (delta C) atTop (𝓝 0) := by
  simpa only [delta,zero_add] using (loss_limit hc).add third_limit

theorem normalized_delta_limit (hc : Summable C) :
    Tendsto (fun n : ℕ => delta C n / (n:ℝ)^d) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (delta_limit hc)
  · exact Eventually.of_forall fun n => div_nonneg (delta_nonneg _ _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_self (delta_nonneg _ _) (one_le_pow₀ (by exact_mod_cast hn))

theorem error_limit (φ : ℝ) (hc : Summable C) :
    Tendsto (fun n : ℕ => error φ C n (1/(n:ℝ))) atTop (𝓝 0) := by
  let L := ∑' z, |C z|
  have h1 := (loss_limit hc).const_mul (3:ℝ)
  have h2 := ((delta_limit hc).const_mul L).sqrt.const_mul (4/min φ (1-φ))
  have h3 := (normalized_delta_limit hc).sqrt.const_mul (2:ℝ)
  have h4 := (show Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const
    (2*(φ*(1-φ))+L)
  simpa only [error,L,mul_zero,zero_mul,zero_add,Real.sqrt_zero] using
    ((((h1.add h2).add (delta_limit hc)).add h3).add third_limit).add h4

theorem sqrt_rate {a b n : ℝ} (hb : 0 ≤ b) (ha : a ≤ b/n) :
    Real.sqrt a ≤ Real.sqrt b / Real.sqrt n := by
  rw [← Real.sqrt_div hb]
  exact Real.sqrt_le_sqrt ha

theorem boundary_scaled (hc : Summable C) (hm : Summable (fun h => radius h * |C h|))
    (n : ℕ) :
    delta C n ≤ ((∑' h, radius h * |C h|)+1/3)/(n:ℝ) := by
  rw [delta,add_div,div_div]
  exact add_le_add (loss_rate hc hm n) le_rfl

#print axioms delta
#print axioms error
#print axioms delta_nonneg
#print axioms third_limit
#print axioms delta_limit
#print axioms normalized_delta_limit
#print axioms error_limit
#print axioms sqrt_rate
#print axioms boundary_scaled
end Paper1.Closure
end
