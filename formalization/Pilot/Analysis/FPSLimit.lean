import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

open Real Filter Topology
noncomputable section
namespace Paper3.Asymptotic

def series (p : ℕ → ℝ) (a : ℝ) := ∑' n : ℕ, p n * a^n / n.factorial
def opt (p : ℕ → ℝ) := sSup ((fun a => a / series p a) '' Set.Ioi 0)

theorem taylor (a : ℝ) : HasSum (fun n : ℕ => a^n / n.factorial) (exp a) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable ℝ a).hasSum

theorem terms {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => p n * a^n / n.factorial) :=
  Summable.of_nonneg_of_le (fun n => by have := (hp n).1; positivity)
    (fun n => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (hp n).2) (by positivity)) (taylor a).summable

theorem exp_bound {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {a : ℝ} (ha : 0 < a) : series p a ≤ exp a := by
  rw [← (taylor a).tsum_eq]
  exact (terms hp ha).tsum_le_tsum
    (fun n => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (hp n).2) (by positivity)) (taylor a).summable

theorem union_error {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (h0 : p 0 = 1) (h1 : p 1 = 1) {A : ℝ}
    (hu : ∀ n : ℕ, 1 - p (n+2) ≤ A * (n+2) * (n+1))
    {a : ℝ} (ha : 0 < a) : exp a - series p a ≤ A * a^2 * exp a := by
  let f := fun n : ℕ => a^n / n.factorial - p n * a^n / n.factorial
  have hf : HasSum f (exp a - series p a) := (taylor a).sub (terms hp ha).hasSum
  have h := hf.summable.sum_add_tsum_nat_add 2
  rw [hf.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one, show f 0 = 0 by simp [f,h0],
    show f 1 = 0 by simp [f,h1], zero_add,zero_add] at h
  rw [← h, ← ((taylor a).mul_left (A*a^2)).tsum_eq]
  apply ((summable_nat_add_iff 2).mpr hf.summable).tsum_le_tsum _
      ((taylor a).mul_left _).summable
  intro i
  dsimp [f]
  rw [← sub_div, ← one_sub_mul, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h' := mul_le_mul_of_nonneg_right (hu i) (show 0 ≤ a^(i+2) by positivity)
  have hf0 : 0 < (i.factorial : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hf0]
  convert mul_le_mul_of_nonneg_right h' hf0.le using 1; ring

theorem envelope {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (h0 : p 0 = 1) (h1 : p 1 = 1) {A : ℝ} (ha : 0 ≤ A) (hb : A < 1/512)
    (hu : ∀ n : ℕ, 1 - p (n+2) ≤ A * (n+2) * (n+1)) :
    1 / exp 1 ≤ opt p ∧ opt p ≤ 1 / ((1 - 256*A) * exp 1) := by
  have hl (a : ℝ) (h : 0 < a) : 1+a+(1/2)*a^2/2 ≤ series p a := by
    have hh := (terms hp h).sum_le_tsum (Finset.range 3)
      (fun i _ => by have := (hp i).1; positivity)
    norm_num [Finset.sum_range_succ, h0, h1, Nat.factorial] at hh
    have h2 : (1:ℝ)/2 ≤ p 2 := by have := hu 0; norm_num at this; linarith
    unfold series
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg a)]
  have hc : 0 < 1 - 256*A := by linarith
  have hi : 0 < (1-256*A)*exp 1 := by positivity
  have hupper : ∀ y ∈ ((fun a => a / series p a) '' Set.Ioi 0),
      y ≤ 1 / ((1-256*A)*exp 1) := by
    rintro _ ⟨a,h,rfl⟩
    change 0 < a at h
    have ht := hl a h
    have hs : 0 < series p a := by linarith [sq_nonneg a]
    rw [div_le_div_iff₀ hs hi]
    by_cases hx : a ≤ 16
    · have he : a * exp 1 ≤ exp a := by
        have hle := mul_le_mul_of_nonneg_right (add_one_le_exp (a-1)) (exp_pos 1).le
        rw [← exp_add, sub_add_cancel] at hle
        linarith
      have hsmall := union_error hp h0 h1 hu h
      have hb' : A*a^2 ≤ 256*A := by
        rw [mul_comm 256]
        exact mul_le_mul_of_nonneg_left (by nlinarith) ha
      nlinarith only [hsmall, mul_le_mul_of_nonneg_right hb' (exp_pos a).le,
        mul_le_mul_of_nonneg_left he hc.le]
    · have h3 : exp 1 < 3 := by linarith [exp_one_lt_d9]
      have h4 : (1 - 256*A)* exp 1 ≤ 3 := by
        nlinarith [mul_nonneg ha (exp_pos 1).le]
      nlinarith [mul_le_mul_of_nonneg_left h4 h.le]
  have hw : 1 / series p 1 ∈ ((fun a => a / series p a) '' Set.Ioi 0) :=
    ⟨(1:ℝ),by norm_num,rfl⟩
  exact ⟨le_trans (one_div_le_one_div_of_le (by linarith [hl 1 zero_lt_one])
    (exp_bound hp zero_lt_one)) (le_csSup ⟨_, hupper⟩ hw),csSup_le ⟨_,hw⟩ hupper⟩

theorem fps_limit (p : ℕ → ℕ → ℝ) (A : ℕ → ℝ)
    (hz : Tendsto A atTop (𝓝 0)) (hn : ∀ d, 0 ≤ A d)
    (hp : ∀ d i, p d i ∈ Set.Icc (0:ℝ) 1)
    (h0 : ∀ d, p d 0 = 1) (h1 : ∀ d, p d 1 = 1)
    (hu : ∀ d (n : ℕ), 1 - p d (n+2) ≤ A d * (n+2) * (n+1)) :
    Tendsto (fun d => opt (p d)) atTop (𝓝 (1 / exp 1)) := by
  have h : ∀ᶠ d in atTop, 1 / exp 1 ≤ opt (p d) ∧
      opt (p d) ≤ 1 / ((1-256*A d)*exp 1) := by
    filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ) < 1/512 by norm_num))] with d hd
    exact envelope (hp d) (h0 d) (h1 d) (hn d) hd (hu d)
  have hlim : Tendsto (fun d => 1 / ((1-256*A d)*exp 1)) atTop (𝓝 (1/exp 1)) := by
    have h' : Tendsto (fun d => (1-256*A d)*exp 1) atTop (𝓝 (exp 1)) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hz.const_mul 256)).mul_const (exp 1)
    exact tendsto_const_nhds.div h' (exp_pos 1).ne'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (h.mono fun _ ha => ha.1) (h.mono fun _ ha => ha.2)

#print axioms taylor
#print axioms terms
#print axioms exp_bound
#print axioms union_error
#print axioms envelope
#print axioms fps_limit
end Paper3.Asymptotic
