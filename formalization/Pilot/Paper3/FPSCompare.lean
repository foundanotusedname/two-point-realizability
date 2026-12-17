import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-! Paper 3, prior audit §6. Slice representation of the FPS two-point
coefficient after integration in the radial variable. For t=|Z₁| the
normalized density is proportional to sqrt(1-t²)^(d-1). Given t,
the radial probability P(R>2t) is max(1-(2t)^d,0). -/
open Real Set MeasureTheory
noncomputable section
namespace Paper3.FPS
set_option maxHeartbeats 800000

def root (t : ℝ) := √(1-t^2)
def weight (d : ℕ) (t : ℝ) := root t ^ (d-1)
def tail (d : ℕ) (t : ℝ) := max (1-(2*t)^d) 0
def Z (d : ℕ) := ∫ t in (0:ℝ)..1, weight d t
def J (d : ℕ) := ∫ t in (0:ℝ)..1, weight d t * tail d t
def q (d : ℕ) := J d / Z d


@[fun_prop]
theorem croot : Continuous root := by unfold root; fun_prop

@[fun_prop]
theorem cweight (d : ℕ) : Continuous (weight d) := by unfold weight; fun_prop

@[fun_prop]
theorem ctail (d : ℕ) : Continuous (tail d) := by unfold tail; fun_prop
theorem wpos (d : ℕ) (t : ℝ) : 0 ≤ weight d t := pow_nonneg (sqrt_nonneg _) _
theorem wsucc {d : ℕ} (hd : 0 < d) (x : ℝ) :
    weight (d+1) x = weight d x * root x := by
  unfold weight
  rw [show d+1-1=d-1+1 by omega, pow_succ]
theorem dec_root : AntitoneOn root (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  apply Real.sqrt_le_sqrt
  nlinarith [hx.1]

theorem dec_tail (d : ℕ) : AntitoneOn (tail d) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  exact max_le_max (sub_le_sub_left (pow_le_pow_left₀ (by linarith [hx.1])
    (by linarith) d) _) le_rfl

theorem inc_tail (d : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    tail d x ≤ tail (d+1) x := by
  unfold tail
  rcases le_total (2*x) 1 with h | h
  · apply max_le_max _ le_rfl
    rw [pow_succ]
    have : 0 ≤ (2*x)^d := pow_nonneg (by linarith [hx.1]) _
    nlinarith
  · have := one_le_pow₀ (n:=d) h
    exact max_le (by exact (sub_nonpos.mpr this).trans (le_max_right _ _)) (le_max_right _ _)

theorem covariance (d : ℕ) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ (root x - root y) * (tail d x - tail d y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg (sub_nonneg.mpr (dec_root hx hy h)) (sub_nonneg.mpr (dec_tail d hx hy h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (dec_root hy hx h))
      (sub_nonpos.mpr (dec_tail d hy hx h))


theorem Z_pos (d : ℕ) : 0 < Z d := by
  let a : ℝ := (1/2)^(d-1)
  have ha : 0 < a := by unfold a; positivity
  have hi := (cweight d).intervalIntegrable (μ:=volume) 0 (1/2)
  have hj := (cweight d).intervalIntegrable (μ:=volume) (1/2) 1
  have hu : (∫ _ in (0:ℝ)..(1/2), a) ≤ ∫ x in (0:ℝ)..(1/2), weight d x := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hi
    intro x hx
    apply pow_le_pow_left₀ (by norm_num)
    have hs := sqrt_le_sqrt (show (1/2:ℝ)^2 ≤ 1-x^2 by nlinarith [hx.1,hx.2])
    rwa [sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)] at hs
  have hv : 0 ≤ ∫ x in (1/2:ℝ)..1, weight d x :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => wpos _ _
  unfold Z
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hu
  linarith

/-- Compare two normalized slice densities by integrating the pointwise
covariance inequality twice. -/
theorem q_succ {d : ℕ} (hd : 0 < d) : q d ≤ q (d+1) := by
  have hJ : ∀ n, Continuous (fun t => weight n t * tail n t) := by intro n; fun_prop
  have inner : ∀ x ∈ Icc (0:ℝ) 1,
      (weight d x * tail d x) * Z (d+1) + weight (d+1) x * J d ≤
      (weight (d+1) x * tail (d+1) x) * Z d + weight d x * J (d+1) := by
    intro x hx
    unfold Z J
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    apply intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro y hy
    have hx' := mul_le_mul_of_nonneg_left (inc_tail d x hx)
      (mul_nonneg (wpos (d+1) x) (wpos d y))
    have hy' := mul_le_mul_of_nonneg_left (inc_tail d y hy)
      (mul_nonneg (wpos (d+1) y) (wpos d x))
    have hc := mul_nonneg (mul_nonneg (wpos d x) (wpos d y)) (covariance d x y hx hy)
    simp only [wsucc hd] at hx' hy' ⊢
    linarith only [hx', hy', hc]
  have he := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x =>
    (weight d x * tail d x) * Z (d+1) + weight (d+1) x * J d)
    (g:=fun x => (weight (d+1) x * tail (d+1) x) * Z d + weight d x * J (d+1))
    zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) inner
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)] at he
  simp only [intervalIntegral.integral_mul_const] at he
  change J d * Z (d+1) + Z (d+1) * J d ≤ J (d+1) * Z d + Z d * J (d+1) at he
  exact (div_le_div_iff₀ (Z_pos _) (Z_pos _)).mpr (by linarith)

theorem J_half (d : ℕ) :
    J d = ∫ x in (0:ℝ)..(1/2), weight d x * (1-(2*x)^d) := by
  have h : Continuous (fun x => weight d x * tail d x) := by fun_prop
  have hu : (∫ x in (1/2:ℝ)..1, weight d x * tail d x) = ∫ _ in (1/2:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    change weight d x * tail d x = 0
    unfold tail
    rw [max_eq_right (sub_nonpos.mpr (one_le_pow₀ (by linarith [hx.1]))), mul_zero]
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 (1/2))
    (h.intervalIntegrable (1/2) 1), hu, intervalIntegral.integral_const, smul_zero, add_zero]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
  change weight d x * tail d x = _
  unfold tail
  rw [max_eq_left (sub_nonneg.mpr (pow_le_one₀ (by linarith [hx.1]) (by linarith [hx.2])))]

theorem Z_two : Z 2 = π/4 := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=1) root
  have hn : ∀ x, root (-x) = root x := by simp [root]
  simp only [hn,neg_zero] at h
  have hu := intervalIntegral.integral_add_adjacent_intervals
    (croot.intervalIntegrable (μ:=volume) (-1) 0) (croot.intervalIntegrable 0 1)
  rw [← h] at hu
  have hv : (∫ t in (-1:ℝ)..1, root t) = π/2 := integral_sqrt_one_sub_sq
  rw [hv] at hu
  simp only [Z,weight,show (2:ℕ)-1=1 by rfl,pow_one]
  linarith

theorem J_two : J 2 = 3 * √3 / 16 := by
  rw [J_half]
  have he : (∫ x in (0:ℝ)..(1/2), weight 2 x * (1-(2*x)^2)) =
      (1/2:ℝ)*root (1/2)^3 - 0*root 0^3 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => x*root x^3) ?_
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    have h : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have hr := (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt h.ne'
    have ht := (hasDerivAt_id' x).mul (hr.pow 3)
    have hs := Real.sq_sqrt h.le
    have hp := Real.sqrt_pos.mpr h
    unfold weight root
    convert ht using 1
    norm_num
    field_simp
    nlinarith [congrArg (fun z => z * (1 - x^2)) hs]
  have hh : root (1/2) = √3/2 := by
    unfold root
    rw [show 1 - (1/2:ℝ)^2 = 3/2^2 by norm_num, sqrt_div (by norm_num),
      sqrt_sq (by norm_num)]
  rw [he,hh]
  linear_combination (√3/16) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem q_two : q 2 = 3*√3/(4*π) := by
  rw [q, J_two,Z_two]
  field_simp
  ring

theorem w_three (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : weight 3 x = 1-x^2 :=
  sq_sqrt (by nlinarith [hx.1,hx.2])

theorem q_three : q 3 = 17/32 := by
  have hu : Z 3 = (1:ℝ)-1^3/3 - (0-0^3/3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => x-x^3/3) ?_
      ((cweight 3).intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [w_three x hx]
    convert (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 3) using 1
    ring
  let g := fun x : ℝ => x - x^3/3 - 2*x^4 + 4*x^6/3
  have hv : J 3 = g (1/2) - g 0 := by
    rw [J_half]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) ?_
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    rw [w_three x ⟨hx.1, by linarith [hx.2]⟩]
    have h := hasDerivAt_id' x
    convert ((h.sub ((h.pow 3).div_const 3)).sub ((h.pow 4).const_mul 2)).add
      (((h.pow 6).const_mul 4).div_const 3) using 1
    ring
  rw [q, hu, hv]
  norm_num [g]

theorem q_lower (d : ℕ) (hd : 2 ≤ d) : 3*√3/(4*π) ≤ q d := by
  rw [← q_two]
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih => exact ih.trans (q_succ (by omega))

def C (p : ℕ → ℝ) (a : ℝ) := ∑' n : ℕ, p n * a^n / n.factorial
def optimum (p : ℕ → ℝ) := sSup ((fun a => a/C p a) '' Ioi (0:ℝ))

structure Coeff (d : ℕ) (p : ℕ → ℝ) : Prop where
  zero : p 0 = 1
  one : p 1 = 1
  two : p 2 = q d
  nn : ∀ n, 0 ≤ p n
  conv : ∀ a : ℝ, 0 < a → Summable (fun n : ℕ => p n * a^n / n.factorial)

theorem fps_quadratic {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    a / (1 + a + q * a ^ 2 / 2) ≤ 1 / (1 + √(2 * q)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := sq_nonneg (a * √(2*q) - 2)
  rw [sub_sq, mul_pow, sq_sqrt (by positivity)] at h
  linarith

theorem fps_opt {d : ℕ} {p : ℕ → ℝ} (h : Coeff d p) (hd : 2 ≤ d) :
    optimum p ≤ 1/(1+√(2*q d)) := by
  have hq : 0 < q d := lt_of_lt_of_le (by positivity) (q_lower d hd)
  unfold optimum
  refine csSup_le ⟨_, (1:ℝ), (show (1:ℝ) ∈ Ioi 0 by simp), rfl⟩ ?_
  rintro _ ⟨a,ha,rfl⟩
  change 0 < a at ha
  have ht : 1 + a + q d * a^2/2 ≤ C p a := by
    have hh := (h.conv a ha).sum_le_tsum (Finset.range 3) (by
      intro n _
      exact div_nonneg (mul_nonneg (h.nn n) (by positivity)) (by positivity))
    norm_num [Finset.sum_range_succ, h.zero,h.one,h.two,Nat.factorial] at hh
    exact hh
  exact (div_le_div_of_nonneg_left ha.le (by positivity) ht).trans (fps_quadratic ha hq)

theorem fps_strict {d : ℕ} {p : ℕ → ℝ} (h : Coeff d p) (hd : 2 ≤ d) :
    optimum p ≤ 1/(1+√(2*q d)) ∧ 1/(1+√(2*q d)) < 524/1000 ∧ (524:ℝ)/1000 < 52536/100000 := by
  refine ⟨fps_opt h hd, ?_, by norm_num⟩
  have ht : 1732/1000 < √3 := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 1732/1000)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : (4134:ℝ)/10000 < q d := by
    refine lt_of_lt_of_le ?_ (q_lower d hd)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.pi_lt_d4]
  have hs : 909/1000 < √(2*q d) := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 909/1000)]
    exact sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

#print axioms croot
#print axioms cweight
#print axioms ctail
#print axioms wpos
#print axioms wsucc
#print axioms dec_root
#print axioms dec_tail
#print axioms inc_tail
#print axioms covariance
#print axioms Z_pos
#print axioms q_succ
#print axioms J_half
#print axioms Z_two
#print axioms J_two
#print axioms q_two
#print axioms w_three
#print axioms q_three
#print axioms q_lower
#print axioms fps_quadratic
#print axioms fps_opt
#print axioms fps_strict
end Paper3.FPS
