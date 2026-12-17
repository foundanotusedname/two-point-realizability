import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Right difference quotients of the Laplace transform. The bound by x
uses only x ≥ 0 and controls the weighted quotient with two moments. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Paper2.Insertion
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

def slopeLaplace (t x : ℝ) := (1-exp (-(t*x)))/t

theorem slope_sandwich {x t : ℝ} (ht : 0 < t) :
    x * exp (-(t*x)) ≤ slopeLaplace t x ∧ slopeLaplace t x ≤ x := by
  rw [slopeLaplace,le_div_iff₀ ht,div_le_iff₀ ht]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (t*x)) (exp_pos (-(t*x))).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  constructor
  · nlinarith only [h]
  · nlinarith only [add_one_le_exp (-(t*x))]

theorem slope_limit {x : ℝ} {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (hl : Tendsto t atTop (𝓝 0)) : Tendsto (fun n => slopeLaplace (t n) x) atTop (𝓝 x) := by
  have h : Tendsto (fun n => x * exp (-(t n*x))) atTop (𝓝 x) := by
    have hu : Tendsto (fun n => exp (-(t n*x))) atTop (𝓝 (exp (-(0*x)))) :=
      (Real.continuous_exp.tendsto _).comp (hl.mul_const x).neg
    simpa only [zero_mul,neg_zero,exp_zero,mul_one] using hu.const_mul x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (slope_sandwich (x:=x) (ht n)).1) (fun n => (slope_sandwich (x:=x) (ht n)).2)

theorem laplace_quotient (hx : Measurable X) (hn : ∀ᵐ z ∂P, 0 ≤ X z)
    (hy : Integrable Y P) (hi : Integrable (fun z => Y z * X z) P)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hl : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ((∫ z, Y z ∂P) - (∫ z, Y z * exp (-(t n * X z)) ∂P)) / t n)
      atTop (𝓝 (∫ z, Y z * X z ∂P)) := by
  let f := fun n z => Y z * slopeLaplace (t n) (X z)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) P := hy.aestronglyMeasurable.mul
    ((measurable_const.sub ((hx.const_mul (t n)).neg.exp)).div_const (t n)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ z ∂P, ‖f n z‖ ≤ |Y z * X z| := by
    filter_upwards [hn] with z hz
    obtain ⟨h1,h2⟩ := slope_sandwich (x:=X z) (ht n)
    have h0 := le_trans (mul_nonneg hz (exp_pos _).le) h1
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hf : ∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 (Y z * X z)) :=
    hn.mono fun z _ => (slope_limit (x:=X z) ht hl).const_mul (Y z)
  have tend := tendsto_integral_of_dominated_convergence (fun z => |Y z * X z|) hm hi.abs hb hf
  apply tend.congr'
  filter_upwards with n
  have he : (fun z => Y z * exp (-(t n * X z))) = fun z => Y z - t n * f n z := by
    funext z
    have h := ht n
    unfold f slopeLaplace
    field_simp
    ring
  rw [he,integral_sub hy ((hi.abs.mono' (hm n) (hb n)).const_mul (t n)),integral_const_mul]
  have h := ht n
  field_simp

#print axioms slopeLaplace
#print axioms slope_sandwich
#print axioms slope_limit
#print axioms laplace_quotient
end Paper2.Insertion
end
