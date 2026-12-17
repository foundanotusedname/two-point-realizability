import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! A count-only pressure inequality. The reference weights are unit
Poisson weights. Only a pointwise upper bound on the actual count masses
is needed. No thermodynamic limit or stability assumption is used. -/
open Real
noncomputable section
namespace Paper2.Selection

theorem count_pressure {p q : ℕ → ℝ} {H B : ℝ}
    (hp : ∀ n, 0 ≤ p n) (sp : Summable p) (sq : Summable q)
    (mp : ∑' n, p n = 1) (mq : ∑' n, q n = 1)
    (sn : Summable (fun n : ℕ => (n:ℝ) * p n))
    (h : ∀ n, p n * exp (B - H * (n:ℝ)) ≤ q n) :
    B ≤ H * ∑' n : ℕ, (n:ℝ) * p n := by
  have hu (n : ℕ) : B * p n ≤ H * ((n:ℝ)*p n) + (q n - p n) := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (B-H*(n:ℝ))) (hp n)
    linarith only [he,h n]
  have hs := (sp.mul_left B).tsum_le_tsum hu ((sn.mul_left H).add (sq.sub sp))
  rw [Summable.tsum_add (sn.mul_left H) (sq.sub sp),Summable.tsum_sub sq sp,
    tsum_mul_left,tsum_mul_left,mp,mq,sub_self,add_zero,mul_one] at hs
  exact hs

def unitCount (V : ℝ) (n : ℕ) := exp (-V) * (V^n / n.factorial)

theorem unit_count_mass (V : ℝ) : Summable (unitCount V) ∧ ∑' n, unitCount V n = 1 := by
  refine ⟨(Real.summable_pow_div_factorial V).mul_left (exp (-V)),?_⟩
  unfold unitCount
  have hh : (∑' n : ℕ, V^n / n.factorial) = exp V := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ V).tsum_eq
  rw [tsum_mul_left,hh,← Real.exp_add,neg_add_cancel,exp_zero]

theorem poisson_comparison {p : ℕ → ℝ} {V H Z : ℝ}
    (hz : 0 < Z) (hp : ∀ n, 0 ≤ p n) (sp : Summable p) (mp : ∑' n, p n = 1)
    (sn : Summable (fun n : ℕ => (n:ℝ) * p n))
    (h : ∀ n, Z * p n ≤ exp (H*n) * (V^n / n.factorial)) :
    log Z - V ≤ H * ∑' n : ℕ, (n:ℝ) * p n := by
  obtain ⟨sq,mq⟩ := unit_count_mass V
  refine count_pressure hp sp sq mp mq sn ?_
  intro n
  have he : exp (log Z - V - H * (n:ℝ)) = Z * exp (-V) / exp (H*n) := by
    rw [exp_sub,sub_eq_add_neg,exp_add,exp_log hz]
  rw [he,← mul_div_assoc,div_le_iff₀ (exp_pos _)]
  unfold unitCount
  calc
    _ = exp (-V) * (Z * p n) := by ring
    _ ≤ exp (-V) * (exp (H*n) * (V^n / n.factorial)) := mul_le_mul_of_nonneg_left (h n) (exp_pos _).le
    _ = _ := by ring

#print axioms count_pressure
#print axioms unit_count_mass
#print axioms poisson_comparison
end Paper2.Selection
end
