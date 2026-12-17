import Pilot.Paper1Closure.WeightedRows
import Pilot.Paper1Closure.CorrectionCov
import Mathlib.Data.Real.Sqrt

/-! Expected correction noise, drift, and mixed terms. The target distribution
can be arbitrary and need not be supported on a deterministic count. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {Ω S : Type} [Fintype Ω] [Fintype S] [DecidableEq S]
variable {p : Ω → ℝ} {X : Ω → Finset S} {k : Ω → ℕ} {t α L : ℝ}

def gap (X : Ω → Finset S) (k : Ω → ℕ) (ω : Ω) := |((X ω).card:ℝ) - k ω|

theorem expected_noise (hp : ∀ ω, 0 ≤ p ω) (hm : weighted p (fun _ => 1) = 1)
    (hk : ∀ ω, p ω ≠ 0 → k ω ≤ Fintype.card S)
    (ht : weighted p (fun ω => gap X k ω ^ 2) ≤ Fintype.card S * t) :
    (∑ i, ∑ j, |weighted p (fun ω => noise (X ω) (k ω) i j)|) ≤
      2 * Real.sqrt (Fintype.card S * t) := by
  have hcs := weighted_cs hp (gap X k) (fun _ => 1)
  simp only [mul_one,one_pow,hm] at hcs
  apply (weighted_matrix hp (fun ω => noise (X ω) (k ω))).trans
  apply le_trans (b:=weighted p (fun ω => 2 * gap X k ω))
  · exact weighted_mono hp fun ω h => noise_bound (X ω) (hk ω h)
  rw [weighted_scale]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hcs.trans ht)) (by norm_num)

theorem expected_drift (hp : ∀ ω, 0 ≤ p ω) (hk : ∀ ω, p ω ≠ 0 → k ω ≤ Fintype.card S)
    (ht : weighted p (fun ω => gap X k ω ^ 2) ≤ Fintype.card S * t) :
    (∑ i, ∑ j, |weighted p (fun ω => drift (X ω) (k ω) i * drift (X ω) (k ω) j)|) ≤
      Fintype.card S * t := by
  apply (weighted_matrix hp (fun ω i j => drift (X ω) (k ω) i * drift (X ω) (k ω) j)).trans
  apply le_trans _ ht
  refine weighted_mono hp fun ω h => le_of_eq ?_
  simp_rw [abs_mul,← mul_sum,← sum_mul,drift_mass (X ω) (hk ω h)]
  exact (sq _).symm

theorem drift_square (hp : ∀ ω, 0 ≤ p ω) (ha : 0 < α) (hS : 0 < Fintype.card S)
    (hl : ∀ ω, p ω ≠ 0 → α * Fintype.card S / 2 ≤ (k ω:ℝ))
    (hu : ∀ ω, p ω ≠ 0 → (k ω:ℝ) ≤ (1 - α/2) * Fintype.card S)
    (ht : weighted p (fun ω => gap X k ω ^ 2) ≤ Fintype.card S * t) (i : S) :
    weighted p (fun ω => drift (X ω) (k ω) i ^ 2) ≤ 4*t/(α^2*Fintype.card S) := by
  let c := 2 / (α * (Fintype.card S:ℝ))
  apply le_trans (b:=weighted p (fun ω => c^2 * gap X k ω ^ 2))
  · refine weighted_mono hp fun ω h => ?_
    have hh := drift_bound (X ω) ha hS (hl ω h) (hu ω h) i
    rw [← mul_pow,← sq_abs (drift (X ω) (k ω) i)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [c,gap,div_mul_eq_mul_div] using hh
  rw [weighted_scale]
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg c)).trans_eq
  unfold c
  field_simp
  ring

theorem mixed_bound (hp : ∀ ω, 0 ≤ p ω) (ha : 0 < α) (hS : 0 < Fintype.card S)
    (hl : ∀ ω, p ω ≠ 0 → α * Fintype.card S / 2 ≤ (k ω:ℝ))
    (hu : ∀ ω, p ω ≠ 0 → (k ω:ℝ) ≤ (1 - α/2) * Fintype.card S)
    (ht : weighted p (fun ω => gap X k ω ^ 2) ≤ Fintype.card S * t)
    (hL : 0 ≤ L) (ht0 : 0 ≤ t) (Y : Ω → S → ℝ)
    (h : ∀ u : S → ℝ, (∀ i, |u i| ≤ 1) →
      weighted p (fun ω => (∑ i, u i * Y ω i)^2) ≤ Fintype.card S * L) :
    (∑ i, ∑ j, |weighted p (fun ω => drift (X ω) (k ω) i * Y ω j)|) ≤
      Fintype.card S * (2/α * Real.sqrt (L*t)) := by
  rw [show (Fintype.card S:ℝ) * (2/α * Real.sqrt (L*t)) =
    ∑ _i : S, (2/α * Real.sqrt (L*t)) by simp [nsmul_eq_mul]]
  apply sum_le_sum
  intro i _
  have hh := weighted_row hp (fun ω => drift (X ω) (k ω) i) Y h
  have he := hh.trans (mul_le_mul_of_nonneg_right (drift_square hp ha hS hl hu ht i)
    (by positivity : 0 ≤ (Fintype.card S:ℝ) * L))
  apply le_of_sq_le_sq _ (by positivity)
  apply he.trans_eq
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hL ht0)]
  field_simp
  ring

#print axioms gap
#print axioms expected_noise
#print axioms expected_drift
#print axioms drift_square
#print axioms mixed_bound
end Paper1.Closure
end
