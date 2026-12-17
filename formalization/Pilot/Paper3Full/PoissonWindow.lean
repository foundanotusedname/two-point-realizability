import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-! Finite-intensity Poisson sampling on an arbitrary measurable mark space.
The count is genuinely unbounded.  Conditional on its value, the marks are iid.
The factorial insertions below count ordered distinct choices. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat
noncomputable section
namespace Paper3.PoissonWindow

theorem count_pgf (r : ℝ≥0) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (∫ n, q^n ∂poissonMeasure r) = exp ((r:ℝ)*(q-1)) := by
  have hi : Integrable (fun n : ℕ => q^n) (poissonMeasure r) := by
    apply (integrable_const (μ:=poissonMeasure r) (1:ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with n
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
    exact pow_le_one₀ h0 h1
  let s : ℝ≥0 := ⟨(r:ℝ)*q, mul_nonneg r.coe_nonneg h0⟩
  have hz (n : ℕ) :
      (poissonPMF r n).toReal • q^n = exp ((r:ℝ)*(q-1)) * poissonPMFReal s n := by
    change (ENNReal.ofReal (poissonPMFReal r n)).toReal * q^n = _
    rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg]
    unfold poissonPMFReal
    change _ = exp ((r:ℝ)*(q-1)) * (exp (-((r:ℝ)*q)) * ((r:ℝ)*q)^n / _)
    rw [← mul_div_assoc, ← mul_assoc, ← exp_add,
      show (r:ℝ)*(q-1) + -((r:ℝ)*q) = -(r:ℝ) by ring, mul_pow]
    ring
  unfold poissonMeasure
  rw [PMF.integral_eq_tsum (poissonPMF r) _ hi]
  simp_rw [hz]
  rw [tsum_mul_left, (poissonPMFRealSum s).tsum_eq, mul_one]

theorem mass_shift (r : ℝ≥0) (n : ℕ) :
    poissonPMFReal r (n+1) * (n+1:ℝ) = (r:ℝ) * poissonPMFReal r n := by
  unfold poissonPMFReal
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- First factorial insertion, with arbitrary observables of the remaining count. -/
theorem mecke_one (r : ℝ≥0) (f : ℕ → ℝ) :
    ∑' n, poissonPMFReal r (n+1) * (n+1:ℝ) * f n =
      r * ∑' n, poissonPMFReal r n * f n := by
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [mass_shift, mul_assoc]

theorem mecke_two (r : ℝ≥0) (f : ℕ → ℝ) :
    ∑' n, poissonPMFReal r (n+2) * (n+2:ℝ) * (n+1:ℝ) * f n =
      (r:ℝ)^2 * ∑' n, poissonPMFReal r n * f n := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have h := mass_shift r (n+1)
  push_cast at h
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring] at h
  rw [h, mul_assoc (r:ℝ) _ ((n:ℝ)+1), mass_shift]
  ring

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

def pgfl (r : ℝ≥0) (f : E → ℝ) :=
  ∫ n, (∫ x : Fin n → E, ∏ i, f (x i) ∂Measure.pi (fun _ => μ)) ∂poissonMeasure r

theorem pgfl_eq (r : ℝ≥0) (f : E → ℝ) (hf : ∀ x, f x ∈ Icc 0 1) :
    pgfl μ r f = exp ((r:ℝ)*((∫ x, f x ∂μ)-1)) := by
  have h : (∫ x, f x ∂μ) ≤ 1 := by
    by_cases hi : Integrable f μ
    · simpa using integral_mono hi (integrable_const (1:ℝ)) (fun x => (hf x).2)
    · rw [integral_undef hi]; norm_num
  unfold pgfl
  have hpi (n : ℕ) : (∫ x : Fin n → E, ∏ i, f (x i) ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x ∂μ)^n := by
    letI : MeasureSpace E := ⟨μ⟩
    letI : SigmaFinite (volume : Measure E) := inferInstanceAs (SigmaFinite μ)
    have z := integral_fintype_prod_eq_pow (Fin n) f
    rw [Fintype.card_fin] at z
    exact z
  simp_rw [hpi]
  exact count_pgf r _ (integral_nonneg (fun x => (hf x).1)) h

theorem int_probability {f : E → ℝ} (hm : Measurable f) (hf : ∀ x, f x ∈ Icc 0 1) :
    Integrable f μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
  exact (hf x).2

theorem no_block (r : ℝ≥0) (b : E → ℝ) (hm : Measurable b)
    (hb : ∀ x, b x ∈ Icc 0 1) :
    pgfl μ r (fun x => 1 - b x) = exp (-(r:ℝ)*(∫ x, b x ∂μ)) := by
  rw [pgfl_eq μ r _ (fun x => ⟨sub_nonneg.mpr (hb x).2,sub_le_self _ (hb x).1⟩),
    integral_sub (integrable_const _) (int_probability μ hm hb)]
  congr 1
  simp

theorem joint_no_block (r : ℝ≥0) (a b : E → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hA : ∀ x, a x ∈ Icc 0 1) (hB : ∀ x, b x ∈ Icc 0 1) :
    pgfl μ r (fun x => (1 - a x)*(1-b x)) =
      exp ((r:ℝ)*(-(∫ x, a x ∂μ)-(∫ x, b x ∂μ)+(∫ x, a x*b x ∂μ))) := by
  have h1 (x) : (1-a x)*(1-b x) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr (hA x).2) (sub_nonneg.mpr (hB x).2),
      (mul_le_of_le_one_right (sub_nonneg.mpr (hA x).2) (sub_le_self _ (hB x).1)).trans
        (sub_le_self _ (hA x).1)⟩
  have hi := int_probability μ ha hA
  have hj := int_probability μ hb hB
  have hk := int_probability μ (ha.mul hb) (fun x => ⟨mul_nonneg (hA x).1 (hB x).1,
    (mul_le_of_le_one_right (hA x).1 (hB x).2).trans (hA x).2⟩)
  rw [pgfl_eq μ r _ h1]
  simp_rw [show ∀ x, (1-a x)*(1-b x) = 1-a x-b x+a x*b x from fun x => by ring]
  have hl : Integrable (fun x => 1 - a x) μ := (integrable_const (1:ℝ)).sub hi
  have hl' : Integrable (fun x => 1 - a x - b x) μ := hl.sub hj
  rw [integral_add hl' hk, integral_sub hl hj, integral_sub (integrable_const _) hi]
  congr 2
  rw [show (∫ _ : E, (1:ℝ) ∂μ) = 1 by simp]
  ring

theorem pass_law {B L t : ℝ} (hL : L ≤ B) (ht : 0 ≤ t) :
    exp (-(B-L)*t) ∈ Icc (0:ℝ) 1 ∧ exp (-(B-L)*t) * exp (-t*L) = exp (-B*t) := by
  refine ⟨⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hL)) ht)⟩,?_⟩
  rw [← exp_add]
  congr 1
  ring

theorem pass_pair (B L C s t b : ℝ) :
    (1-b)*exp (-(B-L)*s)*exp (-(B-L)*t)*exp (-(s+t)*L+min s t*C) =
    (1-b)*exp (-B*(s+t)+min s t*C) := by
  rw [mul_assoc (1-b), ← exp_add, mul_assoc, ← exp_add]
  congr 2
  ring

theorem intensity {B : ℝ} (hB : 0 < B) (T : ℝ) :
    (∫ t in (0:ℝ)..T/B, exp (-B*t)) = (1-exp (-T))/B := by
  have he (t : ℝ) : HasDerivAt (fun u => -exp (-B*u)/B) (exp (-B*t)) t := by
    convert ((((hasDerivAt_id' t).const_mul (-B)).exp).neg.div_const B) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  rw [show -B*(T/B) = -T by field_simp; ring]
  simp
  ring

theorem hard_core_cancel (J D : ℝ) (hD : 1 ≤ D) :
    (1 - (J+(1-J)*(1-1/D)))*D = 1-J := by
  have h : D ≠ 0 := by linarith
  field_simp
  ring


#print axioms count_pgf
#print axioms mass_shift
#print axioms mecke_one
#print axioms mecke_two
#print axioms pgfl_eq
#print axioms int_probability
#print axioms no_block
#print axioms joint_no_block
#print axioms pass_law
#print axioms pass_pair
#print axioms intensity
#print axioms hard_core_cancel
end Paper3.PoissonWindow
