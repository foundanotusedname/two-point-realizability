import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-! Paper 3, STRICT_A2. The cyclic certificate is proved on integer words.
The two signs below are the two diagonal projections of a fourth root of unity.
The use of natural indices allows successors to cross arbitrarily many seams. -/

open Finset MeasureTheory Real
noncomputable section
namespace Paper3.Line

def signA (t : ℕ) : ℤ := if t % 4 ≤ 1 then 1 else -1
def signB (t : ℕ) : ℤ := if t % 4 = 0 ∨ t % 4 = 3 then 1 else -1
def gamma (t : ℕ) : ℤ := if t % 4 = 0 then 1 else if t % 4 = 2 then -1 else 0

set_option maxHeartbeats 1600000

theorem rotA (t : ℕ) : signA (t+1) = signB t := by
  unfold signA signB
  split_ifs <;> omega

theorem rotB (t : ℕ) : signB (t+1) = -signA t := by
  unfold signA signB
  split_ifs <;> omega

theorem diag (t : ℕ) : signA t + signB t = 2 * gamma t := by
  unfold signA signB gamma
  split_ifs <;> omega

def energy (v : ℕ → ℕ) (n : ℕ) : ℤ :=
  (∑ j ∈ range n, (-1 : ℤ)^j * signA (v j)) ^ 2 +
  (∑ j ∈ range n, (-1 : ℤ)^j * signB (v j)) ^ 2

theorem energy_rot (v : ℕ → ℕ) (n : ℕ) :
    energy (fun j => v j + 1) n = energy v n := by
  simp only [energy, rotA, rotB, mul_neg, sum_neg_distrib, neg_sq, add_comm]

theorem energy_head (v : ℕ → ℕ) (n : ℕ) (h : v 0 = 0) :
    energy v (n+1) =
      energy (fun j => v (j+1)) n + 2 +
        4 * ∑ j ∈ range n, (-1 : ℤ)^(j+1) * gamma (v (j+1)) := by
  have heq :
      2 * (∑ j ∈ range n, (-1 : ℤ)^(j+1) * gamma (v (j+1))) =
        -(∑ j ∈ range n, (-1 : ℤ)^j * signA (v (j+1))) -
        (∑ j ∈ range n, (-1 : ℤ)^j * signB (v (j+1))) := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ]
    linear_combination (-1 : ℤ)^j * diag (v (j+1))
  have hA : signA 0 = 1 := by decide
  have hB : signB 0 = 1 := by decide
  simp only [energy, sum_range_succ', h, hA, hB, pow_zero, one_mul]
  simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib] at heq ⊢
  linear_combination -2 * heq

theorem odd_diag (f : ℕ → ℤ) (hf : ∀ j, f j = 1 ∨ f j = -1) :
    1 ≤ (∑ j ∈ range 11, (-1 : ℤ)^j * f j)^2 := by
  have h : ∀ n : ℕ, (∑ j ∈ range n, (-1 : ℤ)^j * f j) % 2 = (n : ℤ) % 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hp : (-1 : ℤ)^n = 1 ∨ (-1 : ℤ)^n = -1 := by
        rcases Nat.even_or_odd n with ev | od
        · exact Or.inl ev.neg_one_pow
        · exact Or.inr od.neg_one_pow
      rcases hp with hp | hp <;> rcases hf n with hn | hn <;> rw [hp, hn] <;> omega
  specialize h 11
  set a := ∑ j ∈ range 11, (-1 : ℤ)^j * f j
  rcases le_or_gt a 0 with ha | ha
  · have : a ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ a := by omega
    nlinarith

theorem energy_eleven (v : ℕ → ℕ) : 2 ≤ energy v 11 := by
  have hA := odd_diag (fun j => signA (v j)) (by intro j; dsimp only; unfold signA; split <;> simp)
  have hB := odd_diag (fun j => signB (v j)) (by intro j; dsimp only; unfold signB; split <;> simp)
  unfold energy
  linarith

def binary (x : ℕ → ℕ) : Prop := ∀ i, x i ≤ 1
def cycle (N : ℕ) (x : ℕ → ℕ) : Prop := ∀ i, x (i+N) = x i
def live (x : ℕ → ℕ) : Prop := ∀ i, ∃ d, x (i+d) = 1

theorem live_of_hit {x : ℕ → ℕ} {N : ℕ} (hN : 0 < N) (hp : cycle N x)
    {t : ℕ} (ht : x t = 1) : live x := by
  intro i
  have hi : i ≤ t + i*N := by
    have := Nat.mul_le_mul_left i hN
    simpa using (show i*1 ≤ t + i*N by omega)
  refine ⟨t+i*N-i, ?_⟩
  rw [Nat.add_sub_of_le hi]
  clear hi
  induction i with
  | zero => simpa
  | succ i ih => rw [Nat.succ_mul, ← add_assoc, hp, ih]

variable {x : ℕ → ℕ} {N : ℕ}

def first (hx : live x) (i : ℕ) := Nat.find (hx i)

theorem first_rot (hx : live x) (hp : cycle N x) (i : ℕ) :
    first hx (i+N) = first hx i := by
  unfold first
  apply le_antisymm
  · apply Nat.find_min'
    rw [add_right_comm, hp]
    exact Nat.find_spec (hx i)
  · apply Nat.find_min'
    have h := Nat.find_spec (hx (i+N))
    rwa [add_right_comm, hp] at h

theorem first_hit (hx : live x) {i : ℕ} (hi : x i = 1) : first hx i = 0 := by
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (hx i) (by simpa))

theorem first_skip (hx : live x) {i : ℕ} (hi : x i = 0) :
    first hx i = first hx (i+1) + 1 := by
  apply le_antisymm
  · apply Nat.find_min'
    rw [← add_assoc, add_right_comm]
    exact Nat.find_spec (hx (i+1))
  · have h : x (i + first hx i) = 1 := Nat.find_spec (hx i)
    have hd : 0 < first hx i := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, add_zero, hi] at h
      contradiction
    have hl : first hx (i+1) ≤ first hx i - 1 := by
      apply Nat.find_min'
      rwa [show i+1+(first hx i-1) = i + first hx i by omega]
    omega

def succs (hx : live x) (i : ℕ) : ℕ → ℕ
  | 0 => first hx i
  | j+1 => first hx i + 1 + succs hx (i + first hx i + 1) j

theorem succs_rot (hx : live x) (hp : cycle N x) (i j : ℕ) :
    succs hx (i+N) j = succs hx i j := by
  induction j generalizing i with
  | zero => exact first_rot hx hp i
  | succ j ih =>
    simp only [succs, first_rot hx hp]
    rw [show i+N+first hx i+1 = i+first hx i+1+N by omega, ih]

theorem succs_hit (hx : live x) {i : ℕ} (hi : x i = 1) (j : ℕ) :
    succs hx i (j+1) = succs hx (i+1) j + 1 := by
  rw [succs, first_hit hx hi, add_zero, zero_add, add_comm 1]

theorem succs_skip (hx : live x) {i : ℕ} (hi : x i = 0) (j : ℕ) :
    succs hx i j = succs hx (i+1) j + 1 := by
  cases j with
  | zero => exact first_skip hx hi
  | succ j =>
    simp only [succs, first_skip hx hi]
    rw [show i+(first hx (i+1)+1) = i+1+first hx (i+1) by omega]
    omega

theorem cyclic_shift {R : Type*} [AddCommGroup R] {f : ℕ → R}
    (hp : ∀ i, f (i+N) = f i) (h : ℕ) :
    ∑ i ∈ range N, f (i+h) = ∑ i ∈ range N, f i := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := sum_range_succ' (fun i => f (i+h)) N
    rw [sum_range_succ, add_comm N h, hp, ih] at hs
    simp only [add_zero, zero_add] at hs
    simp_rw [← add_assoc, add_right_comm _ h 1]
    exact add_right_cancel (hs.symm)

def ranks (hx : live x) (i k : ℕ) : ℤ :=
  ∑ j ∈ range k, gamma (succs hx i (j+1))

def alt (hx : live x) (i k : ℕ) : ℤ :=
  ∑ j ∈ range k, (-1 : ℤ)^(j+1) * gamma (succs hx i (j+1))

theorem particle_transport (hx : live x) (hb : binary x) (hp : cycle N x) (n : ℕ) :
    (∑ i ∈ range N, (x i : ℤ) * energy (succs hx i) (n+1)) =
      (∑ i ∈ range N, (x i : ℤ) * energy (succs hx i) n) +
      (∑ i ∈ range N, (x i : ℤ) * (2 + 4 * alt hx i n)) := by
  let E := fun i => energy (succs hx i) n
  have hE : ∀ i, E (i+N) = E i := by
    intro i
    unfold E
    rw [show succs hx (i+N) = succs hx i from funext (succs_rot hx hp i)]
  have aux : (∑ i ∈ range N, (E (i+1) - E i)) = 0 := by
    rw [sum_sub_distrib, cyclic_shift hE, sub_self]
  conv_rhs => rw [← sum_add_distrib, ← add_zero (∑ i ∈ range N, ((x i:ℤ) * energy (succs hx i) n + (x i:ℤ) * (2+4*alt hx i n))), ← aux, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hbi := hb i
  change _ = _ + (energy (succs hx (i+1)) n - energy (succs hx i) n)
  rcases (show x i = 0 ∨ x i = 1 by omega) with hi | hi
  · have h : energy (succs hx i) n = energy (succs hx (i+1)) n := by
      rw [show succs hx i = fun j => succs hx (i+1) j + 1 from funext (succs_skip hx hi),
        energy_rot]
    simp [hi,h]
  · rw [energy_head (succs hx i) n (show succs hx i 0 = 0 from first_hit hx hi)]
    have h : energy (fun j => succs hx i (j+1)) n = energy (succs hx (i+1)) n := by
      simp_rw [succs_hit hx hi]
      exact energy_rot _ _
    rw [h, hi]
    unfold alt
    ring


def c (k : ℕ) : ℤ := 21 - 2 * (k:ℤ)
def w (k : ℕ) : ℤ := (-1)^k * c k
def L (k : ℕ) := 6*k + 3

theorem weights (hx : live x) (i : ℕ) :
    ∑ n ∈ range 11, (2 + 4 * alt hx i n) =
      22 + 4 * ∑ k ∈ range 10, w (k+1) * ranks hx i (k+1) := by
  simp only [ranks, w, c, alt, sum_range_succ, sum_range_zero]
  norm_num
  ring

theorem gram (hx : live x) (hb : binary x) (hp : cycle N x) :
    0 ≤ ∑ i ∈ range N, (x i : ℤ) *
      (10 + 2 * ∑ k ∈ range 10, w (k+1) * ranks hx i (k+1)) := by
  let E := fun n => ∑ i ∈ range N, (x i : ℤ) * energy (succs hx i) n
  have he : E 11 - E 0 = ∑ i ∈ range N, (x i : ℤ) *
      (22 + 4 * ∑ k ∈ range 10, w (k+1) * ranks hx i (k+1)) := by
    rw [← sum_range_sub E 11]
    have h : ∀ n, E (n+1) - E n =
        ∑ i ∈ range N, (x i : ℤ) * (2 + 4 * alt hx i n) := by
      intro n
      unfold E
      rw [particle_transport hx hb hp, add_sub_cancel_left]
    simp_rw [h]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, weights]
  have h0 : E 0 = 0 := by simp [E, energy]
  have h11 : (∑ i ∈ range N, (x i : ℤ) * 2) ≤ E 11 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (energy_eleven _) (by positivity)
  rw [h0, sub_zero] at he
  rw [he] at h11
  have hh := sub_nonneg.mpr h11
  rw [← sum_sub_distrib] at hh
  apply nonneg_of_mul_nonneg_left _ (by decide : (0:ℤ) < 2)
  rw [sum_mul]
  apply le_trans hh
  exact sum_le_sum fun i _ => le_of_eq (by ring)

def count (x : ℕ → ℕ) (i n : ℕ) := ∑ h ∈ range n, x (i+h)

theorem count_succ (i n : ℕ) :
    count x i (n+1) = count x (i+1) n + x i := by
  unfold count
  rw [sum_range_succ']
  simp only [add_zero, add_assoc, add_comm 1]

theorem count_rot (hp : cycle N x) (i n : ℕ) :
    count x (i+N) n = count x i n := by
  unfold count
  exact sum_congr rfl fun j _ => by rw [add_right_comm, hp]

theorem spatial_sum (hx : live x) (hb : binary x) (i n : ℕ) (f : ℕ → ℤ) :
    (∑ h ∈ range n, (x (i+h) : ℤ) * f h) =
      ∑ j ∈ range (count x i n), f (succs hx i j) := by
  induction n generalizing i f with
  | zero => simp [count]
  | succ n ih =>
    rw [sum_range_succ', count_succ, add_zero]
    have h := ih (i+1) (fun j => f (j+1))
    simp only [add_assoc, add_comm 1] at h
    rw [h]
    have hi := hb i
    rcases (show x i = 0 ∨ x i = 1 by omega) with hi | hi
    · simp [hi, succs_skip hx hi]
    · rw [hi, sum_range_succ' (fun j => f (succs hx i j))]
      simp only [succs_hit hx hi, Nat.cast_one, one_mul, succs, first_hit hx hi, add_zero,
        zero_add, add_comm 1]

theorem sum_trunc (f : ℕ → ℤ) (hf : ∀ j, |f j| ≤ 1) (a b : ℕ) :
    |(∑ j ∈ range a, f j) - ∑ j ∈ range b, f j| ≤ |(a:ℤ)-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (a:ℤ)]
    exact this b a (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg
    (Nat.cast_nonneg d : (0:ℤ) ≤ d)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s:=range d) (f:=fun j => |f (b+j)|) (g:=fun _ => (1:ℤ))
    fun j _ => hf (b+j))

def spatial (x : ℕ → ℕ) (i k : ℕ) : ℤ :=
  ∑ h ∈ range (6*k+2), (x (i+1+h) : ℤ) * gamma (h+1)

def excess (a : ℕ) (k : ℕ) : ℤ := max ((a:ℤ)-k-1) 0
def deficit (a : ℕ) (k : ℕ) : ℤ := max ((k:ℤ)-a) 0
def Q (a k : ℕ) : ℤ := ((a:ℤ)-k) * ((a:ℤ)-k-1)

theorem truncation (hx : live x) (hb : binary x) (i k : ℕ) (hi : x i = 1) :
    |ranks hx i k - spatial x i k| ≤
      excess (count x i (L k)) k + deficit (count x (i+1) (L k)) k := by
  let f := fun j => gamma (succs hx (i+1) j + 1)
  let t := count x (i+1) (6*k+2)
  let b := count x (i+1) (L k)
  have ht : t ≤ b ∧ b ≤ t + 1 := by
    have h : b = t + x (i+1+(6*k+2)) := sum_range_succ _ _
    have := hb (i+1+(6*k+2))
    omega
  have hg : gamma (6*k+2+1) = 0 := by unfold gamma; split_ifs <;> omega
  have hT : spatial x i k = ∑ j ∈ range t, f j :=
    spatial_sum hx hb (i+1) (6*k+2) (fun j => gamma (j+1))
  have hB : spatial x i k = ∑ j ∈ range b, f j := by
    have h := spatial_sum hx hb (i+1) (6*k+2+1) (fun j => gamma (j+1))
    rw [sum_range_succ, hg, mul_zero, add_zero] at h
    exact h
  have hR : ranks hx i k = ∑ j ∈ range k, f j := by
    simp only [ranks, succs_hit hx hi, f]
  have hf : ∀ j, |f j| ≤ 1 := by
    intro j
    unfold f gamma
    split_ifs <;> norm_num
  have hm : count x i (L k) = t+1 := by
    change count x i (6*k+2+1) = _
    rw [count_succ, hi]
  rw [hm, hR]
  change _ ≤ excess (t+1) k + deficit b k
  unfold excess deficit
  by_cases hk : k ≤ t
  · rw [hT]
    exact (sum_trunc f hf k t).trans (by rw [abs_le]; constructor <;> omega)
  · rw [hB]
    exact (sum_trunc f hf k b).trans (by rw [abs_le]; constructor <;> omega)

theorem Q_bound (a k : ℕ) : 2 * (excess a k + deficit a k) ≤ Q a k := by
  unfold excess deficit Q
  rcases lt_trichotomy (a:ℤ) k with h | h | h
  · rw [max_eq_right (by omega), max_eq_left (by omega)]
    nlinarith [show (a:ℤ) ≤ k - 1 by omega]
  · simp [h]
  · rw [max_eq_left (by omega), max_eq_right (by omega)]
    rcases (show (a:ℤ) = k+1 ∨ (a:ℤ) ≥ k+2 by omega) with hh | hh
    · simp [hh]
    · nlinarith

def term (x : ℕ → ℕ) (i k : ℕ) : ℤ :=
  2 * w k * ((x i:ℤ) * spatial x i k) + c k * Q (count x i (L k)) k

def F (N : ℕ) (x : ℕ → ℕ) : ℤ :=
  ∑ i ∈ range N, (10 * (x i:ℤ) + ∑ k ∈ range 10, term x i (k+1))

theorem rank_to_term (hx : live x) (hb : binary x) (hp : cycle N x)
    {k : ℕ} (hk : k ≤ 10) :
    (∑ i ∈ range N, 2 * w k * ((x i:ℤ) * ranks hx i k)) ≤
      ∑ i ∈ range N, term x i k := by
  have hc : 0 ≤ c k := by unfold c; omega
  let D := fun i => 2 * c k * deficit (count x i (L k)) k
  have hD : ∀ i, D (i+N) = D i := by intro i; unfold D; rw [count_rot hp]
  have hZ : (∑ i ∈ range N, (D (i+1) - D i)) = 0 := by
    rw [sum_sub_distrib, cyclic_shift hD, sub_self]
  conv_rhs => rw [← add_zero (∑ i ∈ range N, term x i k), ← hZ, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h :
      |(x i:ℤ) * (ranks hx i k - spatial x i k)| ≤
        excess (count x i (L k)) k + deficit (count x (i+1) (L k)) k := by
    have hi := hb i
    rcases (show x i = 0 ∨ x i = 1 by omega) with hi | hi
    · simp only [hi, Nat.cast_zero, zero_mul, abs_zero]
      exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    · rw [hi, Nat.cast_one, one_mul]
      exact truncation hx hb i k hi
  have hw : |w k| = c k := by simp [w, abs_mul, abs_pow, abs_of_nonneg hc]
  have hmul := (le_abs_self (w k * ((x i:ℤ) * (ranks hx i k - spatial x i k))))
  rw [abs_mul, hw] at hmul
  have hu := hmul.trans (mul_le_mul_of_nonneg_left h hc)
  have hv := mul_le_mul_of_nonneg_left (Q_bound (count x i (L k)) k) hc
  unfold term D
  linear_combination 2 * hu + hv

/-- STRICT_A2 (2). No exclusion condition is needed on the periodic word. -/
theorem cyclic_binary_nonneg (hN : 0 < N) (hb : binary x) (hp : cycle N x) : 0 ≤ F N x := by
  by_cases hh : ∃ t, x t = 1
  · obtain ⟨t,ht⟩ := hh
    have hx := live_of_hit hN hp ht
    refine (gram hx hb hp).trans ?_
    unfold F
    simp only [mul_add, mul_sum, sum_add_distrib]
    have h : (∑ i ∈ range N, (x i:ℤ) * 10) = ∑ i ∈ range N, 10 * (x i:ℤ) :=
      sum_congr rfl fun i _ => mul_comm _ _
    rw [h]
    apply add_le_add_left
    rw [sum_comm, sum_comm (s:=range N) (t:=range 10)]
    refine sum_le_sum fun k hk => ?_
    have hl := mem_range.mp hk
    apply le_trans _ (rank_to_term hx hb hp (k:=k+1) (by omega))
    exact sum_le_sum fun i _ => le_of_eq (by ring)
  · push_neg at hh
    have hz : ∀ i, x i = 0 := fun i => by have := hb i; specialize hh i; omega
    unfold F
    apply sum_nonneg
    intro i _
    simp only [term, hz, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine sum_nonneg fun k hk => mul_nonneg ?_ ?_
    · have := mem_range.mp hk
      unfold c
      omega
    · exact le_trans (mul_nonneg (by decide) (add_nonneg (le_max_right _ _)
        (le_max_right _ _))) (Q_bound _ _)


/-! Lag expansion. A window of length n+1 adds one new term at each lag 1..n. -/

def mass (N : ℕ) (x : ℕ → ℕ) : ℝ := ∑ i ∈ range N, (x i:ℝ)
def lag (N : ℕ) (x : ℕ → ℕ) (h : ℕ) : ℝ :=
  ∑ i ∈ range N, (x i:ℝ) * (x (i+h):ℝ)
def fac (N : ℕ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range N, ((count x i n:ℝ) * ((count x i n:ℝ)-1))

theorem count_mass (hp : cycle N x) (n : ℕ) :
    ∑ i ∈ range N, (count x i n : ℝ) = n * mass N x := by
  simp only [count, Nat.cast_sum]
  rw [sum_comm]
  have h : ∀ i, (x (i+N):ℝ) = x i := by intro i; rw [hp]
  simp_rw [cyclic_shift (f:=fun i => (x i:ℝ)) h]
  simp [mass]

theorem fac_succ (hp : cycle N x) (hb : binary x) (n : ℕ) :
    fac N x (n+1) = fac N x n + 2 * ∑ h ∈ range n, lag N x (h+1) := by
  let g := fun i => (count x i n:ℝ) * ((count x i n:ℝ)-1)
  have hg : ∀ i, g (i+N) = g i := by intro i; unfold g; rw [count_rot hp]
  change _ = (∑ i ∈ range N, g i) + _
  rw [← cyclic_shift hg 1]
  unfold lag fac
  rw [sum_comm (s:=range n), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ h ∈ range n, (x i:ℝ) * (x (i+(h+1)):ℝ) =
      (x i:ℝ) * (count x (i+1) n:ℝ) := by
    rw [← mul_sum, count, Nat.cast_sum]
    simp only [add_assoc, add_comm 1]
  rw [he, count_succ, Nat.cast_add]
  have hi := hb i
  unfold g
  rcases (show x i = 0 ∨ x i = 1 by omega) with hi | hi <;> rw [hi] <;> push_cast <;> ring

theorem displacement (hp : cycle N x) (hb : binary x) (n : ℕ) :
    fac N x (n+1) = 2 * ∑ h ∈ range n, ((n:ℝ)-h) * lag N x (h+1) := by
  induction n with
  | zero =>
    rw [fac_succ hp hb]
    simp [fac,count]
  | succ n ih =>
    rw [fac_succ hp hb, ih, ← mul_add]
    congr 1
    rw [sum_range_succ (fun h => lag N x (h+1)) n, ← add_assoc, ← sum_add_distrib,
      sum_range_succ _ n]
    push_cast
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring

def comb (N : ℕ) (x : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ h ∈ range (6*k+2), (gamma (h+1):ℝ) * lag N x (h+1)

theorem term_sum (hp : cycle N x) (k : ℕ) :
    (∑ i ∈ range N, (term x i k:ℝ)) =
      2 * (w k:ℝ) * comb N x k + (c k:ℝ) *
        (fac N x (L k) - 2 * k * (L k:ℝ) * mass N x + N * (k:ℝ) * (k+1:ℝ)) := by
  have hs : (∑ i ∈ range N, (x i:ℝ) * (spatial x i k:ℝ)) = comb N x k := by
    simp only [comb, lag, spatial, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => ?_
    rw [show i+1+h = i+(h+1) by omega]
    ring
  have hq : (∑ i ∈ range N, (Q (count x i (L k)) k:ℝ)) =
      fac N x (L k) - 2 * k * (L k:ℝ) * mass N x + N * (k:ℝ) * (k+1:ℝ) := by
    have he : (N:ℝ) * k * (k+1:ℝ) = ∑ _i ∈ range N, (k:ℝ)*(k+1:ℝ) := by
      simp [mul_assoc]
    rw [he, mul_assoc (2 * (k:ℝ)), ← count_mass hp, mul_sum, fac, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Q
    push_cast
    ring
  simp only [term, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    sum_add_distrib, ← mul_sum]
  rw [hs,hq]


/-! Integrable expectation calculus on an arbitrary probability space. -/
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def HasMean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) :=
  Integrable f μ ∧ (∫ ω, f ω ∂μ) = a

namespace HasMean

variable {f g : Ω → ℝ} {a b : ℝ}
theorem plus (u : HasMean μ f a) (v : HasMean μ g b) :
    HasMean μ (fun ω => f ω + g ω) (a+b) :=
  ⟨u.1.add v.1, by rw [integral_add u.1 v.1, u.2, v.2]⟩

theorem minus (u : HasMean μ f a) (v : HasMean μ g b) :
    HasMean μ (fun ω => f ω - g ω) (a-b) :=
  ⟨u.1.sub v.1, by rw [integral_sub u.1 v.1, u.2, v.2]⟩

theorem scale (u : HasMean μ f a) (r : ℝ) :
    HasMean μ (fun ω => r * f ω) (r*a) :=
  ⟨u.1.const_mul r, by rw [integral_const_mul, u.2]⟩

theorem const [IsProbabilityMeasure μ] (r : ℝ) :
    HasMean μ (fun _ => r) r := ⟨integrable_const _, by simp⟩

theorem sum {n : ℕ} {v : ℕ → Ω → ℝ} {s : ℕ → ℝ}
    (h : ∀ i < n, HasMean μ (v i) (s i)) :
    HasMean μ (fun ω => ∑ i ∈ range n, v i ω) (∑ i ∈ range n, s i) := by
  have hv : ∀ i ∈ range n, Integrable (v i) μ := fun i hi => (h i (mem_range.mp hi)).1
  refine ⟨integrable_finset_sum _ hv, ?_⟩
  rw [integral_finset_sum _ hv]
  exact sum_congr rfl fun i hi => (h i (mem_range.mp hi)).2

theorem same {n : ℕ} {v : ℕ → Ω → ℝ}
    (h : ∀ i < n, HasMean μ (v i) a) :
    HasMean μ (fun ω => ∑ i ∈ range n, v i ω) ((n:ℝ)*a) := by
  simpa using sum (s:=fun _ => a) h

theorem transport (u : HasMean μ f a) (h : ∀ᵐ ω ∂μ, f ω = g ω) (he : a = b) :
    HasMean μ g b :=
  ⟨u.1.congr h, by rw [← integral_congr_ae h, u.2, he]⟩

theorem nonneg (u : HasMean μ f a) (h : ∀ᵐ ω ∂μ, 0 ≤ f ω) : 0 ≤ a :=
  u.2 ▸ integral_nonneg_of_ae h
end HasMean

def pair (p : ℝ) (h : ℕ) : ℝ := if h < 3 then 0 else if h = 3 then p^2/2 else p^2

/-- A straight window. The law of the binary variables need not be rotation invariant. -/
structure BinLaw (μ : Measure Ω) (N : ℕ) (X : Ω → ℕ → ℕ) (p : ℝ) : Prop where
  bits : ∀ᵐ ω ∂μ, ∀ i < N, X ω i ≤ 1
  one : ∀ i < N, HasMean μ (fun ω => (X ω i:ℝ)) p
  two : ∀ i h, 0 < h → i+h < N →
    HasMean μ (fun ω => (X ω i:ℝ) * (X ω (i+h):ℝ)) (pair p h)

def wrap (N : ℕ) (x : ℕ → ℕ) (i : ℕ) := x (i%N)

theorem wrap_cycle (N : ℕ) (x : ℕ → ℕ) : cycle N (wrap N x) := by
  intro i
  simp [wrap]

variable {X : Ω → ℕ → ℕ} {p : ℝ}

theorem BinLaw.wrap_binary (b : BinLaw μ N X p) (hN : 0 < N) :
    ∀ᵐ ω ∂μ, binary (wrap N (X ω)) := by
  filter_upwards [b.bits] with ω hω
  exact fun i => hω _ (Nat.mod_lt _ hN)

theorem BinLaw.mass (b : BinLaw μ N X p) :
    HasMean μ (fun ω => Line.mass N (wrap N (X ω))) (N*p) := by
  apply HasMean.same
  intro i hi
  simpa only [wrap, Nat.mod_eq_of_lt hi] using b.one i hi

/-- Of the N ordered pairs, h have linear separation N-h. -/
theorem BinLaw.lag (b : BinLaw μ N X p) {h : ℕ} (hh : 0 < h) (hN : h+4 ≤ N) :
    HasMean μ (fun ω => Line.lag N (wrap N (X ω)) h)
      (((N:ℝ)-h) * pair p h + h * p^2) := by
  have u : HasMean μ
      (fun ω => ∑ i ∈ range (N-h), (wrap N (X ω) i:ℝ) * (wrap N (X ω) (i+h):ℝ))
      (((N-h:ℕ):ℝ)*pair p h) := by
    apply HasMean.same
    intro i hi
    have hi' : i+h < N := by omega
    simp only [wrap, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (show i<N by omega)]
    exact b.two _ _ hh hi'
  have v : HasMean μ
      (fun ω => ∑ i ∈ range h, (wrap N (X ω) (N-h+i):ℝ) * (wrap N (X ω) (N-h+i+h):ℝ))
      ((h:ℝ)*p^2) := by
    apply HasMean.same
    intro i hi
    have ht : N-h+i < N := by omega
    have he : N-h+i+h = i+N := by omega
    simp only [wrap, he, Nat.add_mod_right, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (show i < N by omega)]
    have q := b.two i (N-h) (by omega) (by omega)
    rw [show pair p (N-h) = p^2 by unfold pair; split_ifs <;> first | rfl | omega] at q
    simpa only [add_comm i (N-h), mul_comm] using q
  apply (u.plus v).transport
  · filter_upwards with ω
    unfold Line.lag
    rw [← sum_range_add (fun i => (wrap N (X ω) i:ℝ) * (wrap N (X ω) (i+h):ℝ)) (N-h) h,
      Nat.sub_add_cancel (show h ≤ N by omega)]
  · rw [Nat.cast_sub (show h ≤ N by omega)]

theorem BinLaw.lag_sum (b : BinLaw μ N X p) {n : ℕ} (hN : n+7 ≤ N) :
    HasMean μ (fun ω => ∑ h ∈ range (n+3), Line.lag N (wrap N (X ω)) (h+1))
      ((((n:ℝ)+1/2)*N + 9/2) * p^2) := by
  induction n with
  | zero =>
    have u := b.lag (h:=1) (by decide) (by omega)
    have v := b.lag (h:=2) (by decide) (by omega)
    have w := b.lag (h:=3) (by decide) (by omega)
    apply ((u.plus v).plus w).transport
    · filter_upwards with ω
      simp [sum_range_succ]
    · norm_num [pair]
      ring
  | succ n ih =>
    have t := b.lag (h:=n+3+1) (by omega) (by omega)
    apply ((ih (by omega)).plus t).transport
    · filter_upwards with ω
      rw [show n.succ+3 = n+3+1 by omega, sum_range_succ _ (n+3)]
    · rw [show pair p (n+3+1) = p^2 by unfold pair; split_ifs <;> first | rfl | omega]
      push_cast
      ring

theorem BinLaw.fac (b : BinLaw μ N X p) {n : ℕ} (hN : n+6 ≤ N) :
    HasMean μ (fun ω => Line.fac N (wrap N (X ω)) (n+3))
      (((n:ℝ)^2*N + 9*n + 8) * p^2) := by
  induction n with
  | zero =>
    have u := b.lag (h:=1) (by decide) (by omega)
    have v := b.lag (h:=2) (by decide) (by omega)
    apply ((u.scale 4).plus (v.scale 2)).transport
    · filter_upwards [b.wrap_binary (by omega)] with ω hω
      rw [displacement (wrap_cycle _ _) hω 2]
      norm_num [sum_range_succ]
      ring
    · norm_num [pair]
      ring
  | succ n ih =>
    have t := b.lag_sum (n:=n) (by omega)
    apply ((ih (by omega)).plus (t.scale 2)).transport
    · filter_upwards [b.wrap_binary (by omega)] with ω hω
      rw [show n.succ+3 = n+3+1 by omega, fac_succ (wrap_cycle _ _) hω (n+3)]
    · push_cast
      ring

def tailSign (n : ℕ) : ℤ := if n%4 = 1 ∨ n%4 = 2 then 1 else 0
theorem tailSign_succ (n : ℕ) : tailSign (n+1) = tailSign n + gamma (n+3+1) := by
  unfold tailSign gamma
  split_ifs <;> omega

theorem BinLaw.cos_sum (b : BinLaw μ N X p) {n : ℕ} (hN : n+7 ≤ N) :
    HasMean μ (fun ω => ∑ h ∈ range (n+3), (gamma (h+1):ℝ) * Line.lag N (wrap N (X ω)) (h+1))
      (((tailSign n:ℝ)*N - 2) * p^2) := by
  induction n with
  | zero =>
    have u := b.lag (h:=1) (by decide) (by omega)
    have v := b.lag (h:=2) (by decide) (by omega)
    have w := b.lag (h:=3) (by decide) (by omega)
    apply (((u.scale 0).plus (v.scale (-1))).plus (w.scale 0)).transport
    · filter_upwards with ω
      norm_num [sum_range_succ,gamma]
    · norm_num [pair,tailSign]
  | succ n ih =>
    have t := b.lag (h:=n+3+1) (by omega) (by omega)
    apply ((ih (by omega)).plus (t.scale (gamma (n+3+1)))).transport
    · filter_upwards with ω
      rw [show n.succ+3 = n+3+1 by omega, sum_range_succ _ (n+3)]
    · rw [show pair p (n+3+1) = p^2 by unfold pair; split_ifs <;> first | rfl | omega, tailSign_succ]
      push_cast
      ring

def termValue (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  2 * (w k:ℝ) * (((tailSign (6*k-1):ℝ)*N - 2) * p^2) +
  (c k:ℝ) * (((6*(k:ℝ))^2*N + 9*(6*(k:ℝ)) + 8) * p^2 -
    2 * k * (L k:ℝ) * (N*p) + N * (k:ℝ) * (k+1:ℝ))

variable [IsProbabilityMeasure μ]

theorem BinLaw.term (b : BinLaw μ N X p) (hN : 66 ≤ N) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 10) :
    HasMean μ (fun ω => ∑ i ∈ range N, (Line.term (wrap N (X ω)) i k:ℝ))
      (termValue N p k) := by
  have h := b.cos_sum (n:=6*k-1) (by omega)
  rw [show 6*k-1+3 = 6*k+2 by omega] at h
  have t := b.fac (n:=6*k) (by omega)
  apply ((h.scale (2 * (w k:ℝ))).plus
    (((t.minus (b.mass.scale (2 * k * (L k:ℝ)))).plus
      (HasMean.const (N * (k:ℝ) * (k+1:ℝ)))).scale (c k))).transport
  · filter_upwards with ω
    exact (term_sum (wrap_cycle _ _) k).symm
  · unfold termValue
    push_cast
    rfl

def P_poly (δ : ℝ) : ℝ := 73150 * δ ^ 2 + 14020 * δ - 50

noncomputable def delta_star : ℝ :=
  100 / (14020 + √(14020 ^ 2 + 4 * 73150 * 50))


theorem coefficient_audit (N : ℕ) (p : ℝ) :
    36 * (10 * (N*p) + ∑ k ∈ range 10, termValue N p (k+1)) =
      N * P_poly (1-6*p) + 21630 * (1 - (1-6*p))^2 := by
  norm_num [sum_range_succ, termValue, c, w, L, tailSign, P_poly]
  ring

theorem BinLaw.certificate (b : BinLaw μ N X p) (hN : 66 ≤ N) :
    36 * (∫ ω, (F N (wrap N (X ω)):ℝ) ∂μ) =
      N * P_poly (1-6*p) + 21630 * (1 - (1-6*p))^2 ∧
    0 ≤ N * P_poly (1-6*p) + 21630 * (1 - (1-6*p))^2 := by
  have ht := HasMean.sum (n:=10) (v:=fun k ω =>
    ∑ i ∈ range N, (Line.term (wrap N (X ω)) i (k+1):ℝ)) (s:=fun k => termValue N p (k+1))
    (fun k hk => b.term hN (k:=k+1) (by omega) (by omega))
  have he : HasMean μ (fun ω => (F N (wrap N (X ω)):ℝ))
      (10 * (N*p) + ∑ k ∈ range 10, termValue N p (k+1)) := by
    apply ((b.mass.scale 10).plus ht).transport _ rfl
    filter_upwards with ω
    simp only [F, Line.mass, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, sum_add_distrib, mul_sum]
    rw [sum_comm (s:=range 10)]
  rw [← coefficient_audit]
  refine ⟨by rw [he.2], mul_nonneg (by norm_num) (he.nonneg ?_)⟩
  filter_upwards [b.wrap_binary (by omega)] with ω hω
  exact_mod_cast cyclic_binary_nonneg (N:=N) (by omega) hω (wrap_cycle _ _)

/-- Finite-N certificate passed to the genuine limit N → ∞ over ℝ. -/
theorem line_asymptotic_poly (δ : ℝ)
    (hcert : ∀ N : ℕ, 66 ≤ N → 0 ≤ (N : ℝ) * P_poly δ + 21630 * (1 - δ) ^ 2) :
    0 ≤ P_poly δ := by
  by_contra hlt
  push_neg at hlt
  set c : ℝ := 21630 * (1 - δ) ^ 2
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 66 (c / (-P_poly δ)))
  have h66 : 66 ≤ N0 := by
    have h1 : (66 : ℝ) < N0 := lt_of_le_of_lt (le_max_left _ _) hN0
    exact_mod_cast le_of_lt h1
  have hpos : 0 < -P_poly δ := neg_pos.mpr hlt
  have hgt : c / (-P_poly δ) < N0 := lt_of_le_of_lt (le_max_right _ _) hN0
  have hmul : c < (N0 : ℝ) * (-P_poly δ) := (div_lt_iff₀ hpos).mp hgt
  have hnonneg := hcert N0 h66
  linarith

/-- Exact quadratic positivity yields δ ≥ δ_* for δ ≥ 0. -/
theorem delta_ge_delta_star (δ : ℝ) (hδ : 0 ≤ δ) (hP : 0 ≤ P_poly δ) :
    delta_star ≤ δ := by
  unfold delta_star P_poly at *
  have hdisc_pos : 0 < (14020 : ℝ) ^ 2 + 4 * 73150 * 50 := by norm_num
  set s := √((14020 : ℝ) ^ 2 + 4 * 73150 * 50)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 14020 ^ 2 + 4 * 73150 * 50 := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hdenom_pos : 0 < 14020 + s := by linarith
  rw [div_le_iff₀ hdenom_pos]
  -- Equivalently show (14020 + s) * δ ≥ 100
  -- Multiply P(δ) ≥ 0 by 4 * 73150: (2*73150*δ + 14020)^2 ≥ s^2
  have hsq : s ^ 2 ≤ (2 * 73150 * δ + 14020) ^ 2 := by nlinarith
  have hlin : s ≤ 2 * 73150 * δ + 14020 := by
    nlinarith [sq_nonneg (2 * 73150 * δ + 14020 - s)]
  -- Note 100 / (14020 + s) = (s - 14020) / (2 * 73150)
  have hident : (s - 14020) * (14020 + s) = 2 * 73150 * 100 := by nlinarith
  nlinarith

/-- Explicit decimal bound δ_* > 0.00350233360755 over ℝ. -/
theorem delta_star_gt : (350233360755 : ℝ) / 10 ^ 14 < delta_star := by
  unfold delta_star
  set s := √((14020 : ℝ) ^ 2 + 4 * 73150 * 50)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 14020 ^ 2 + 4 * 73150 * 50 := Real.sq_sqrt (by norm_num)
  have hdenom_pos : 0 < 14020 + s := by linarith
  rw [div_lt_div_iff₀ (by positivity) hdenom_pos]
  -- Need s < 100 * 10^14 / 350233360755 - 14020
  have hs_lt : s < (100 * (10 : ℝ) ^ 14 / 350233360755) - 14020 := by
    have hR_pos : 0 < (100 * (10 : ℝ) ^ 14 / 350233360755) - 14020 := by norm_num
    nlinarith [sq_nonneg (s - ((100 * (10 : ℝ) ^ 14 / 350233360755) - 14020)),
               show ((14020 : ℝ) ^ 2 + 4 * 73150 * 50) <
                 ((100 * (10 : ℝ) ^ 14 / 350233360755) - 14020) ^ 2 by norm_num]
  linarith


/-! Interval counts in [0,D] with the hard-core step factorial moment law.
The disjoint-rectangle hypothesis integrates out the second coordinate.
The same-interval hypothesis uses the two equal triangles in that square. -/

def area (s t l : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..l, max 0 (min l (t-s+l-z-1))

def squareArea (l : ℝ) : ℝ := 2 * ∫ z in (0:ℝ)..l, max 0 (l-z-1)

theorem short_area : squareArea (1/3) = 0 := by
  have h : (∫ z in (0:ℝ)..(1/3), max 0 (1/3-z-1)) =
      ∫ _ in (0:ℝ)..(1/3), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/3)] at hz
    exact max_eq_left (by linarith [hz.1])
  rw [squareArea,h]; simp

theorem large_area (l : ℝ) (hl : 1 ≤ l) : squareArea l = (l-1)^2 := by
  have h : Continuous (fun z : ℝ => max 0 (l-z-1)) := by fun_prop
  have hu : (∫ z in (0:ℝ)..l-1, max 0 (l-z-1)) =
      ∫ z in (0:ℝ)..l-1, ((l-1)-z) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by linarith : (0:ℝ) ≤ l-1)] at hz
    change max 0 (l-z-1) = l-1-z
    rw [max_eq_right (by linarith [hz.2])]
    ring
  have hv : (∫ z in (l-1)..l, max 0 (l-z-1)) = ∫ _ in (l-1)..l, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by linarith : l-1 ≤ l)] at hz
    exact max_eq_left (by linarith [hz.1])
  unfold squareArea
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 (l-1))
    (h.intervalIntegrable (l-1) l), hu, hv,
    intervalIntegral.integral_sub (intervalIntegrable_const)
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

def start (i : ℕ) := (i:ℝ)/3

theorem bin_area (ρ : ℝ) (i h : ℕ) :
    ρ^2 * area (start i) (start (i+h)) (1/3) = pair (ρ/3) h := by
  unfold area start
  rw [Nat.cast_add]
  let f := fun z : ℝ => max 0 (min (1/3) (((i:ℝ)+h)/3-i/3+1/3-z-1))
  have hu : ∀ z ∈ Set.uIcc (0:ℝ) (1/3), 0 ≤ z ∧ z ≤ 1/3 := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/3)]
    exact fun _ hz => hz
  change ρ^2 * (∫ z in (0:ℝ)..(1/3), f z) = _
  rcases lt_trichotomy h 3 with hh | hh | hh
  · have he : (∫ z in (0:ℝ)..(1/3), f z) = ∫ _ in (0:ℝ)..(1/3), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      have ht : (h:ℝ) ≤ 2 := by exact_mod_cast (show h ≤ 2 by omega)
      unfold f
      exact max_eq_left (le_trans (min_le_right _ _) (by linarith [(hu z hz).1]))
    rw [he]; simp [pair, hh]
  · have he : (∫ z in (0:ℝ)..(1/3), f z) = ∫ z in (0:ℝ)..(1/3), ((1:ℝ)/3-z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      have ht : (h:ℝ) = 3 := by exact_mod_cast hh
      obtain ⟨hz1,hz2⟩ := hu z hz
      change max 0 (min (1/3) (((i:ℝ)+h)/3-i/3+1/3-z-1)) = 1/3-z
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
    rw [he, intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
      smul_eq_mul, hh]
    norm_num [pair]
    ring
  · have he : (∫ z in (0:ℝ)..(1/3), f z) = ∫ _ in (0:ℝ)..(1/3), ((1:ℝ)/3) := by
      apply intervalIntegral.integral_congr
      intro z hz
      have ht : (4:ℝ) ≤ h := by exact_mod_cast (show 4 ≤ h by omega)
      change max 0 (min (1/3) (((i:ℝ)+h)/3-i/3+1/3-z-1)) = 1/3
      rw [min_eq_left (by linarith [(hu z hz).2]), max_eq_right (by norm_num)]
    rw [he, intervalIntegral.integral_const, smul_eq_mul]
    simp only [pair, if_neg (not_lt.mpr hh.le), if_neg (Ne.symm hh.ne)]
    ring

structure StepLaw (μ : Measure Ω) (Y : Ω → ℝ → ℝ → ℕ) (ρ D : ℝ) : Prop where
  first : ∀ a l : ℝ, 0 ≤ a → 0 ≤ l → a+l ≤ D →
    HasMean μ (fun ω => (Y ω a l : ℝ)) (ρ*l)
  factorial : ∀ a l : ℝ, 0 ≤ a → 0 ≤ l → a+l ≤ D →
    HasMean μ (fun ω => (Y ω a l : ℝ) * ((Y ω a l : ℝ)-1)) (ρ^2 * squareArea l)
  disjoint : ∀ a b l : ℝ, 0 ≤ a → 0 ≤ l → a+l ≤ b → b+l ≤ D →
    HasMean μ (fun ω => (Y ω a l : ℝ) * (Y ω b l : ℝ)) (ρ^2 * area a b l)

variable {Y : Ω → ℝ → ℝ → ℕ} {ρ D : ℝ}

omit [IsProbabilityMeasure μ] in
theorem StepLaw.bins (s : StepLaw μ Y ρ D) (hN : (N:ℝ)/3 ≤ D) :
    BinLaw μ N (fun ω i => Y ω (start i) (1/3)) (ρ/3) := by
  have hi : ∀ i < N, start i + 1/3 ≤ D := by
    intro i hi
    have ht : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
    unfold start
    linarith
  have hs : ∀ i, 0 ≤ start i := by intro i; unfold start; positivity
  constructor
  · rw [ae_all_iff]
    intro i
    by_cases h : i < N
    · have hf := s.factorial _ _ (hs i) (by norm_num) (hi i h)
      rw [short_area,mul_zero] at hf
      have hz := (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards with ω
        change 0 ≤ (Y ω (start i) (1/3):ℝ) * ((Y ω (start i) (1/3):ℝ)-1)
        cases Y ω (start i) (1/3) with
        | zero => simp
        | succ n => push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n]) hf.1).mp hf.2
      filter_upwards [hz] with ω hω _
      change (Y ω (start i) (1/3):ℝ) * ((Y ω (start i) (1/3):ℝ)-1) = 0 at hω
      rcases mul_eq_zero.mp hω with hω | hω
      · have : Y ω (start i) (1/3) = 0 := by exact_mod_cast hω
        omega
      · have : Y ω (start i) (1/3) = 1 := by exact_mod_cast sub_eq_zero.mp hω
        omega
    · exact Filter.Eventually.of_forall (fun _ hi => False.elim (h hi))
  · intro i h
    rw [show ρ/3 = ρ*(1/3) by ring]
    exact s.first _ _ (hs i) (by norm_num) (hi i h)
  · intro i h hh ht
    rw [← bin_area ρ i h]
    refine s.disjoint _ _ _ (hs i) (by norm_num) ?_ (hi (i+h) ht)
    have : (1:ℝ) ≤ h := by exact_mod_cast hh
    unfold start
    push_cast
    linarith

theorem StepLaw.endpoint (s : StepLaw μ Y (1/2) D) (hN : 433 ≤ N) (hd : (N:ℝ)/3 ≤ D) :
    False := by
  have ht := ((s.bins hd).certificate (by omega)).2
  have hm : (433:ℝ) ≤ N := by exact_mod_cast hN
  norm_num [P_poly] at ht
  linarith

theorem endpoint_433 (s : StepLaw μ Y (1/2) (433/3)) : False :=
  s.endpoint (N:=433) (by decide) (by norm_num)

theorem endpoint_512 (s : StepLaw μ Y (1/2) (512/3)) : False :=
  s.endpoint (N:=512) (by decide) (by norm_num)

theorem StepLaw.variance (s : StepLaw μ Y ρ D) (hl : 1 ≤ D) :
    0 ≤ D * (ρ * (1-2*ρ)) + ρ^2 := by
  have h := s.first 0 D le_rfl (by linarith) (by linarith)
  have q := s.factorial 0 D le_rfl (by linarith) (by linarith)
  rw [large_area D hl] at q
  have u := ((q.plus h).minus (h.scale (2*ρ*D))).plus (HasMean.const ((ρ*D)^2))
  have hu := u.nonneg (by
    filter_upwards with ω
    nlinarith only [sq_nonneg ((Y ω 0 D:ℝ) - ρ*D)])
  linarith

/-- Any real interval count process with the step first and factorial second
moments on all finite windows obeys the strict real bound. -/
theorem rho_strict_upper_1d (h : ∀ D : ℝ, 0 ≤ D → StepLaw μ Y ρ D) :
    350233360755 / (10:ℝ)^14 < delta_star ∧ delta_star ≤ 1 - 2*ρ ∧
    ρ < 498248833196225 / 10^15 := by
  have hd : 0 ≤ 1-2*ρ := by
    by_contra! hneg
    have hr : 0 < ρ := by linarith
    have ht : 0 < -(ρ * (1-2*ρ)) := by nlinarith
    set l := 1 + ρ^2 / (-(ρ * (1-2*ρ)))
    have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
    have hv := (h l (by linarith)).variance hl
    have he : (l-1) * (-(ρ * (1-2*ρ))) = ρ^2 := by
      unfold l
      rw [add_sub_cancel_left, div_mul_cancel₀ _ ht.ne']
    nlinarith
  have hP : 0 ≤ P_poly (1-2*ρ) := by
    apply line_asymptotic_poly
    intro n hn
    have hs := h ((n:ℝ)/3) (by positivity)
    have ht := ((hs.bins (N:=n) le_rfl).certificate hn).2
    rw [show 1-6*(ρ/3) = 1-2*ρ by ring] at ht
    exact ht
  have he := delta_ge_delta_star _ hd hP
  refine ⟨delta_star_gt, he, ?_⟩
  linarith [delta_star_gt]

#print axioms rotA
#print axioms rotB
#print axioms diag
#print axioms energy_rot
#print axioms energy_head
#print axioms odd_diag
#print axioms energy_eleven
#print axioms live_of_hit
#print axioms first_rot
#print axioms first_hit
#print axioms first_skip
#print axioms succs_rot
#print axioms succs_hit
#print axioms succs_skip
#print axioms cyclic_shift
#print axioms particle_transport
#print axioms weights
#print axioms gram
#print axioms count_succ
#print axioms count_rot
#print axioms spatial_sum
#print axioms sum_trunc
#print axioms truncation
#print axioms Q_bound
#print axioms rank_to_term
#print axioms cyclic_binary_nonneg
#print axioms count_mass
#print axioms fac_succ
#print axioms displacement
#print axioms term_sum
#print axioms HasMean.plus
#print axioms HasMean.minus
#print axioms HasMean.scale
#print axioms HasMean.const
#print axioms HasMean.sum
#print axioms HasMean.same
#print axioms HasMean.transport
#print axioms HasMean.nonneg
#print axioms wrap_cycle
#print axioms BinLaw.wrap_binary
#print axioms BinLaw.mass
#print axioms BinLaw.lag
#print axioms BinLaw.lag_sum
#print axioms BinLaw.fac
#print axioms tailSign_succ
#print axioms BinLaw.cos_sum
#print axioms BinLaw.term
#print axioms coefficient_audit
#print axioms BinLaw.certificate
#print axioms line_asymptotic_poly
#print axioms delta_ge_delta_star
#print axioms delta_star_gt
#print axioms short_area
#print axioms large_area
#print axioms bin_area
#print axioms StepLaw.bins
#print axioms StepLaw.endpoint
#print axioms endpoint_433
#print axioms endpoint_512
#print axioms StepLaw.variance
#print axioms rho_strict_upper_1d
end Paper3.Line
