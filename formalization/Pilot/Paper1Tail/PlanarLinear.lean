import Pilot.Paper1Tail.PlanarMeasurable
import Pilot.Paper1Tail.PlanarRadial

/-! Finite additivity and vanishing on constants of the averaged
signed displacement action. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {ε S M : ℝ} {I : Type*}

theorem action_sub_const (ε S : ℝ) (f : Plane → ℝ) (c : ℝ) :
    action ε S (fun z => f z - c) = action ε S f := by
  have h (t : Template) (r : ℝ) : pairSum t r (fun z => f z - c) = pairSum t r f := by
    simp only [pairSum,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,t.mass,
      mul_zero,zero_mul,Finset.sum_const_zero,sub_zero]
  unfold action
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  exact congrArg ((r^3)⁻¹ * ·) (h (template u) r)

theorem pair_meas (t : Template) {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (fun r => pairSum t r f) := by
  unfold pairSum
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul (hf.comp (measurable_id.smul measurable_const))

theorem test_sum (t : Template) (hs : 0 < S) (A : Finset I) (f : I → Plane → ℝ)
    (hm : ∀ i ∈ A, Measurable (f i)) (hb : ∀ i ∈ A, ∀ z, |f i z| ≤ M) :
    t.test S (fun z => ∑ i ∈ A, f i z) = ∑ i ∈ A, t.test S (f i) := by
  have hi (i) (h : i ∈ A) := weighted_int hs (pair_meas t (hm i h))
    (fun r => pair_bound t r (hb i h))
  have he (r : ℝ) : pairSum t r (fun z => ∑ i ∈ A, f i z) = ∑ i ∈ A, pairSum t r (f i) := by
    unfold pairSum
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s:=A)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change (∫ r in Ioi S, (r^3)⁻¹ * pairSum t r (fun z => ∑ i ∈ A, f i z)) = _
  simp only [he,Finset.mul_sum]
  exact integral_finset_sum A hi

theorem action_sum (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (A : Finset I) (f : I → Plane → ℝ) (hm : ∀ i ∈ A, Measurable (f i))
    (hb : ∀ i ∈ A, ∀ z, |f i z| ≤ M) :
    action ε S (fun z => ∑ i ∈ A, f i z) = ∑ i ∈ A, action ε S (f i) := by
  letI := triangles_prob he ht
  have hi (i) (h : i ∈ A) : Integrable (fun u => (template u).test S (f i)) (triangles ε) := by
    have h₀ : Measurable (fun u => (template u).test S (f i)) :=
      test_meas measurable_id (f:=fun _ => f i) ((hm i h).comp measurable_snd) S
    refine (integrable_const (2*M/S^2)).mono' h₀.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact test_bound hs _ (hb i h)
  unfold action
  simp_rw [test_sum _ hs A f hm hb]
  exact integral_finset_sum A hi

#print axioms action_sub_const
#print axioms pair_meas
#print axioms test_sum
#print axioms action_sum
end Paper1Tail.Planar
end
