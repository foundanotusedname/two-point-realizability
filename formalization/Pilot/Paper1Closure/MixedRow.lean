import Pilot.Paper1Closure.CrossEstimate

/-! Cauchy--Schwarz for the actual correction row. The sign vector is chosen
from the integrated mixed moments, before taking the signed variance. -/
open MeasureTheory Finset Paper1.Boxes Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {φ : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}

theorem quadratic_test {X : Type} [MeasurableSpace X] {ν : Measure X} (f g : X → ℝ)
    (hf : Integrable (fun ω => f ω ^ 2) ν) (hg : Integrable (fun ω => g ω ^ 2) ν)
    (hfg : Integrable (fun ω => f ω * g ω) ν) (t : ℝ) :
    0 ≤ (∫ ω, f ω ^ 2 ∂ν) - 2*t*(∫ ω, f ω*g ω ∂ν) + t^2*(∫ ω, g ω ^ 2 ∂ν) := by
  have ha : Integrable (fun ω => f ω ^ 2 - 2*t*(f ω*g ω)) ν := hf.sub (hfg.const_mul _)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub hf (hfg.const_mul _),← integral_add ha (hg.const_mul (t^2))]
  apply integral_nonneg
  intro x
  change 0 ≤ f x ^ 2 - 2*t*(f x*g x) + t^2*g x ^ 2
  exact (sq_nonneg (f x - t*g x)).trans_eq (by ring)

theorem scalar_cs {a b c : ℝ} (hb : 0 ≤ b) (h : ∀ t : ℝ, 0 ≤ a - 2*t*c + t^2*b) :
    c^2 ≤ a*b := by
  rcases hb.eq_or_lt with e | hp
  · subst b
    by_cases hc : c = 0
    · simp [hc]
    have hj := h ((a+1)/(2*c))
    have he : 2*((a+1)/(2*c))*c = a+1 := by field_simp; ring
    linarith
  · have hj := h (c/b)
    have hh : (a - 2*(c/b)*c + (c/b)^2*b)*b = a*b - c^2 := by field_simp; ring
    exact sub_nonneg.mp (hh ▸ mul_nonneg hj hp.le : 0 ≤ a*b-c^2)

theorem cross_row (hμ : BinaryLaw φ C μ) (hc : Summable C) (f : Field d → ℝ)
    (hf : Continuous f) :
    (∑ j : Site d n, |∫ ω, f ω * deviation φ (embed j) ω ∂μ|)^2 ≤
      (∫ ω, f ω ^ 2 ∂μ) * ((n:ℝ)^d * ∑' z, |C z|) := by
  letI := hμ.1
  let c := fun j : Site d n => ∫ ω, f ω * deviation φ (embed j) ω ∂μ
  let u := fun j => if 0 ≤ c j then (1:ℝ) else -1
  have hu (j) : |u j| ≤ 1 := by unfold u; split <;> norm_num
  let g := signedSum φ u
  have hg : Continuous g := continuous_finset_sum _ fun i _ =>
    continuous_const.mul (deviation_cont φ (embed i))
  have hi (v : Field d → ℝ) (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have he : (∫ ω, f ω * g ω ∂μ) = ∑ j, |c j| := by
    have hv (ω) : f ω * g ω = ∑ i, u i * (f ω * deviation φ (embed i) ω) := by
      unfold g signedSum
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp_rw [hv]
    rw [integral_finset_sum _ (fun i _ => (hi _ (hf.mul (deviation_cont φ (embed i)))).const_mul _)]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    change u j * c j = |c j|
    unfold u
    split
    next h => rw [one_mul,abs_of_nonneg h]
    next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  change (∑ j, |c j|)^2 ≤ _
  rw [← he]
  have hgg : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hh := quadratic_test (ν:=μ) f g (hi _ (hf.pow 2)) (hi _ (hg.pow 2)) (hi _ (hf.mul hg))
  exact (scalar_cs hgg hh).trans (mul_le_mul_of_nonneg_left (signed_variance hμ hc u hu)
    (integral_nonneg fun _ => sq_nonneg _))

#print axioms quadratic_test
#print axioms scalar_cs
#print axioms cross_row
end Paper1.Closure
end
