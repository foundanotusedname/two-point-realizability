import Pilot.Paper1Boxes.PlanePartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Quantitative choice of how many whole boxes to transfer to the partial
remainder, and the capacity bound after that transfer. -/
noncomputable section
namespace Paper1.Closure
variable {α η : ℝ} {N n s B : ℕ}

def reserve (α : ℝ) (N s : ℕ) := ⌈8*(s:ℝ)/(α*N)⌉₊

theorem reserve_zero (α : ℝ) (N : ℕ) : reserve α N 0 = 0 := by simp [reserve]

theorem reserve_bounds (ha : 0 < α) (hN : 0 < N) (s : ℕ) :
    8*(s:ℝ) ≤ α*(reserve α N s * (N:ℝ)) ∧
      (reserve α N s:ℝ)*N ≤ (8/α)*(s:ℝ) + N := by
  have hpos : (0:ℝ) < α*N := by positivity
  have hlo := (div_le_iff₀ hpos).mp (Nat.le_ceil (8*(s:ℝ)/(α*N)))
  have hhi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(s:ℝ)/(α*N))
  unfold reserve
  constructor
  · exact hlo.trans_eq (by ring)
  · apply (mul_le_mul_of_nonneg_right hhi.le (Nat.cast_nonneg (α:=ℝ) N)).trans_eq
    field_simp
    ring

theorem reserve_fits (ha : 0 < α) (hN : 0 < N)
    (hs : (1+8/α)*(s:ℝ)+N ≤ min η (1/2) * (s+B*(N:ℝ))) :
    reserve α N s ≤ B ∧ ((s + reserve α N s * N:ℕ):ℝ) ≤ η * (s+B*(N:ℝ)) := by
  have hu := (reserve_bounds ha hN s).2
  have h0 : (0:ℝ) ≤ s+B*(N:ℝ) := by positivity
  have he := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h0)
  have hh := hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)
  constructor
  · have hle : (reserve α N s:ℝ)*N ≤ B*(N:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) s]
    have hN' : (0:ℝ) < N := by positivity
    exact_mod_cast (le_of_mul_le_mul_right hle hN')
  · push_cast
    linarith

theorem reserve_capacity (ha : 0 < α) (hN : 0 < N) (hn : 8/α ≤ (n:ℝ))
    {b : ℕ} (hb : (b:ℝ)/2 ≤ 2*s + 2*((s:ℝ)+reserve α N s*N)/n) :
    (b:ℝ) ≤ α*((s + reserve α N s*N:ℕ):ℝ) := by
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have h8 := (div_le_iff₀ ha).mp hn
  have hl := (reserve_bounds ha hN s).1
  let P := (s:ℝ)+reserve α N s*N
  have hp : 0 ≤ P := by unfold P; positivity
  have h1 : 8*(s:ℝ) ≤ α*P := by unfold P; linarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) s)]
  have h2 : 2*P/n ≤ α*P/4 := by
    apply (div_le_iff₀ hn').mpr
    calc
      2*P = 8*P / 4 := by ring
      _ ≤ (n:ℝ)*α*P / 4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hp) (by norm_num)
      _ = α*P/4*(n:ℝ) := by ring
  push_cast
  change (b:ℝ) ≤ α*P
  change (b:ℝ)/2 ≤ 2*s+2*P/n at hb
  have h3 : 2*(s:ℝ) ≤ α*P/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact le_trans (le_of_eq (by ring : 2*(s:ℝ)*4 = 8*s)) h1
  calc
    (b:ℝ) = (b:ℝ)/2*2 := by ring
    _ ≤ (α*P/4 + α*P/4)*2 := mul_le_mul_of_nonneg_right (hb.trans (add_le_add h3 h2)) (by norm_num)
    _ = α*P := by ring

#print axioms reserve
#print axioms reserve_zero
#print axioms reserve_bounds
#print axioms reserve_fits
#print axioms reserve_capacity
end Paper1.Closure
end
