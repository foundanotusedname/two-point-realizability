import Pilot.Paper1Closure.BoxInput
import Pilot.Paper1Closure.ErrorRate
import Pilot.Paper1Closure.MatrixEstimate

/-! Independent finite target and original binary sample. The target can be the
law of the counts of a full box after conditioning on the arrow configuration. -/
open Paper1.Boxes Paper1Full.Resampling Finset MeasureTheory
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {φ : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}
variable {I : Type} [Fintype I] {r : I → ℝ}

def joint (μ : Measure (Field d)) (n : ℕ) (r : I → ℝ) (z : I × Finset (Site d n)) :=
  r z.1 * sampleLaw μ n z.2

omit [Fintype I] in
theorem joint_nonneg (hr : ∀ a, 0 ≤ r a) (z : I × Finset (Site d n)) :
    0 ≤ joint μ n r z := mul_nonneg (hr _) (sample_probability _ _)

theorem joint_avg (μ : Measure (Field d)) (n : ℕ) (r : I → ℝ)
    (f : I × Finset (Site d n) → ℝ) : weighted (joint μ n r) f =
      weighted r (fun a => avg (sampleLaw μ n) (fun X => f (a,X))) := by
  unfold weighted
  rw [Fintype.sum_prod_type]
  simp only [joint,avg,mul_sum,mul_assoc]

theorem joint_sample (μ : Measure (Field d)) (hm : weighted r (fun _ => 1) = 1)
    (g : Finset (Site d n) → ℝ) :
    weighted (joint μ n r) (fun z => g z.2) = avg (sampleLaw μ n) g := by
  rw [joint_avg]
  have he : (∑ a, r a) = 1 := by simpa [weighted] using hm
  simp [weighted,← sum_mul,he]

theorem joint_target [IsProbabilityMeasure μ] (n : ℕ) (r g : I → ℝ) :
    weighted (joint μ n r) (fun z => g z.1) = weighted r g := by
  rw [joint_avg]
  have he : (∑ X, sampleLaw μ n X) = 1 := by simpa [avg] using sample_mass (μ:=μ) n
  simp [avg,← sum_mul,he]

theorem joint_mass [IsProbabilityMeasure μ] (n : ℕ) (hm : weighted r (fun _ => 1) = 1) :
    weighted (joint μ n r) (fun _ => 1) = 1 :=
  (joint_sample μ hm (n:=n) (fun _ => 1)).trans (sample_mass n)

theorem joint_cov (hμ : BinaryLaw φ C μ) (hm : weighted r (fun _ => 1) = 1)
    (i j : Site d n) : before (joint μ n r) Prod.snd φ i j = C (diff i j) := by
  unfold before
  exact (joint_sample μ hm (fun X => (occ i X-φ)*(occ j X-φ))).trans (sample_cov hμ i j)

theorem joint_signs (hμ : BinaryLaw φ C μ) (hc : Summable C) (hm : weighted r (fun _ => 1) = 1)
    (u : Site d n → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    weighted (joint μ n r) (fun z => (∑ i, u i * (occ i z.2 - φ))^2) ≤
      (n:ℝ)^d * ∑' h, |C h| := by
  letI := hμ.1
  rw [joint_sample μ hm (fun X => (∑ i, u i * (occ i X - φ))^2),sample_expected]
  simp_rw [sample_occ]
  exact signed_variance hμ hc u hu

theorem joint_product {J : Type} [Fintype J] (p : I → ℝ) (q : J → ℝ) (f : I → ℝ) (g : J → ℝ) :
    weighted (fun z : I × J => p z.1 * q z.2) (fun z => f z.1 * g z.2) =
      weighted p f * weighted q g := by
  unfold weighted
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem joint_gap (hμ : BinaryLaw φ C μ) (hc : Summable C) (hz : (∑' h, C h) = 0)
    (hn : 0 < n) (hm : weighted r (fun _ => 1) = 1) (K : I → ℕ)
    (h0 : weighted r (fun a => (K a:ℝ) - (n:ℝ)^d * φ) = 0)
    (h2 : weighted r (fun a => ((K a:ℝ) - (n:ℝ)^d * φ)^2) ≤ (n:ℝ)^d / (3*n)) :
    weighted (joint μ n r) (fun z => gap Prod.snd (fun w => K w.1) z ^ 2) ≤
      (n:ℝ)^d * delta C n := by
  letI := hμ.1
  let A := fun X : Finset (Site d n) => (X.card:ℝ) - (n:ℝ)^d * φ
  let B := fun a => (K a:ℝ) - (n:ℝ)^d * φ
  have he (z : I × Finset (Site d n)) : gap Prod.snd (fun w => K w.1) z ^ 2 =
      A z.2 ^ 2 + B z.1 ^ 2 + (-2)*(B z.1 * A z.2) := by
    rw [gap,sq_abs]
    unfold A B
    ring
  have hx : weighted (joint μ n r) (fun z => B z.1 * A z.2) = 0 := by
    change weighted (fun z : I × Finset (Site d n) => r z.1 * sampleLaw μ n z.2) _ = _
    rw [joint_product,show weighted r B = 0 from h0,zero_mul]
  simp_rw [he]
  rw [weighted_add,weighted_add,weighted_scale,hx,mul_zero,add_zero,
    joint_sample μ hm (fun X => A X ^ 2),joint_target n r (fun a => B a ^ 2),
    delta,mul_add,← mul_div_assoc,mul_one]
  exact add_le_add (sample_fluctuation hμ hc hz hn) h2

#print axioms joint
#print axioms joint_nonneg
#print axioms joint_avg
#print axioms joint_sample
#print axioms joint_target
#print axioms joint_mass
#print axioms joint_cov
#print axioms joint_signs
#print axioms joint_product
#print axioms joint_gap
end Paper1.Closure
end
