import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Paper 1, inverse filtering. Finite filters with real coefficients.
The product with the block polynomial leaves one Cesàro error. -/
open Filter Finset Function
open scoped Topology
noncomputable section
namespace Paper1Phase.Spectral

def block (m : ℕ) (z : ℂ) := ∑ j ∈ range m, z^j

def average (n : ℕ) (w : ℂ) := (∑ j ∈ range n, w^j) / (n : ℂ)

def inverseApprox (m n : ℕ) (z : ℂ) :=
  (∑ r ∈ range n, (1-z) * ∑ k ∈ range r, (z^m)^k) / (n : ℂ)

theorem finite_filter_identity (m : ℕ) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    block m z * inverseApprox m n z = 1 - average n (z^m) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold block inverseApprox average
  rw [← mul_div_assoc, Finset.mul_sum]
  have step (r : ℕ) : (∑ j ∈ range m, z^j) * ((1-z) * ∑ k ∈ range r, (z^m)^k) =
      1 - (z^m)^r := by
    rw [← mul_assoc, mul_comm _ (1-z), mul_neg_geom_sum, mul_neg_geom_sum]
  simp_rw [step]
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, card_range, nsmul_eq_mul,
    mul_one, div_self hn']

theorem average_bound (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) : ‖average n w‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [average,hn]
  rw [average,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0 : ℝ) < n)).mpr
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hw]

theorem average_vanishes {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ 1) :
    Tendsto (fun n => average n w) atTop (𝓝 0) := by
  have h : w - 1 ≠ 0 := sub_ne_zero.mpr hne
  have bound (n : ℕ) : ‖∑ k ∈ range n, w^k‖ ≤ 2 / ‖w-1‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr h), ← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, hw, one_pow, norm_one]; norm_num)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
      Tendsto (fun n : ℕ => (2 / ‖w-1‖) / (n : ℝ)) atTop (𝓝 0))
  rw [average,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (bound n) (Nat.cast_nonneg _)

theorem block_nonzero {m : ℕ} {z : ℂ} (hne : z^m ≠ 1) : block m z ≠ 0 := by
  intro hb
  have h : (1-z) * block m z = 1 - z^m := mul_neg_geom_sum z m
  rw [hb,mul_zero] at h
  exact hne (sub_eq_zero.mp h.symm).symm

theorem inverseApprox_eq {m n : ℕ} (hn : 0 < n) {z : ℂ} (hne : z^m ≠ 1) :
    inverseApprox m n z = (1 - average n (z^m)) * (block m z)⁻¹ := by
  rw [← finite_filter_identity m hn z, mul_comm (block m z), mul_assoc,
    mul_inv_cancel₀ (block_nonzero hne), mul_one]

theorem inverseApprox_bound {m : ℕ} (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hne : z^m ≠ 1) :
    ‖inverseApprox m n z‖ ≤ 2 * ‖(block m z)⁻¹‖ := by
  by_cases hn : n = 0
  · simp [inverseApprox,hn]
  rw [inverseApprox_eq (Nat.pos_of_ne_zero hn) hne,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  have h := average_bound n (w := z^m) (by rw [norm_pow, hz, one_pow])
  rw [norm_one]
  linarith

theorem inverseApprox_limit {m : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (hne : z^m ≠ 1) :
    Tendsto (fun n => inverseApprox m n z) atTop (𝓝 (block m z)⁻¹) := by
  have h := average_vanishes (w := z^m) (by rw [norm_pow,hz,one_pow]) hne
  have ht := ((tendsto_const_nhds (x := (1 : ℂ))).sub h).mul_const (block m z)⁻¹
  rw [sub_zero,one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (inverseApprox_eq hn hne).symm

theorem integer_jump {Ω : Type*} (T : Ω → Ω) (G : Ω → ℝ) (X : Ω → ℤ)
    {m : ℕ} {φ : ℝ} {ω : Ω}
    (h : (∑ j ∈ range m, G (T^[j] ω)) = (X ω : ℝ) - φ)
    (h' : (∑ j ∈ range m, G (T^[j] (T ω))) = (X (T ω) : ℝ) - φ) :
    G (T^[m] ω) - G ω = ((X (T ω) - X ω : ℤ) : ℝ) := by
  have eq := sum_range_succ (fun j => G (T^[j] ω)) m
  rw [sum_range_succ' (fun j => G (T^[j] ω)) m] at eq
  simp only [iterate_succ_apply,iterate_zero_apply] at eq
  rw [Int.cast_sub]
  linarith

#print axioms finite_filter_identity
#print axioms average_bound
#print axioms average_vanishes
#print axioms block_nonzero
#print axioms inverseApprox_eq
#print axioms inverseApprox_bound
#print axioms inverseApprox_limit
#print axioms integer_jump
end Paper1Phase.Spectral
end
