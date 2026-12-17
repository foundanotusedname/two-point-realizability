import Pilot.Paper1Tail.PlanarLinear
import Pilot.Paper1Tail.PlanarGeometric

/-! Absolute summation of the annuli appearing in the count covariance.
Both the radial and the averaged kernels refer to the actual half-open
intervals in the sampling density. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {ε S M : ℝ} {f : Plane → ℝ}

def annulus (ε S : ℝ) (f : Plane → ℝ) :=
  ∫ u, (∫ r in Ico S (100*S), (r^3)⁻¹ * pairSum (template u) r f) ∂triangles ε

theorem test_annulus (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (t : Template) :
    (∫ r in Ico S (100*S), (r^3)⁻¹ * pairSum t r f) = t.test S f - t.test (100*S) f := by
  have hi := weighted_int hs (pair_meas t hf) (fun r => pair_bound t r hb)
  have h : Ioc S (100*S) = Ioi S \ Ioi (100*S) := by ext; simp
  rw [Measure.restrict_congr_set (μ:=volume) Ico_ae_eq_Ioc,h,
    integral_diff measurableSet_Ioi hi (Ioi_subset_Ioi (by linarith))]
  rfl

theorem annulus_diff (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    annulus ε S f = action ε S f - action ε (100*S) f := by
  letI := triangles_prob he ht
  have hi {R} (hr : 0 < R) : Integrable (fun u => (template u).test R f) (triangles ε) := by
    have h₀ : Measurable (fun u => (template u).test R f) :=
      test_meas measurable_id (f:=fun _ => f) (hf.comp measurable_snd) R
    refine (integrable_const (2*M/R^2)).mono' h₀.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact test_bound hr _ hb
  unfold annulus action
  simp_rw [test_annulus hs hf hb]
  exact integral_sub (hi hs) (hi (by positivity))

theorem action_summable (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hb : ∀ z, |f z| ≤ M) : Summable (fun j : ℕ => action ε (S*100^j) f) := by
  refine Summable.of_norm_bounded _ (penalty_sum.summable.mul_left (2*M/S^2)) ?_
  intro j
  rw [Real.norm_eq_abs]
  refine (action_bound he ht (by positivity : 0 < S*100^j) hb).trans_eq ?_
  rw [mul_pow,div_mul_eq_div_div,div_eq_mul_inv (2*M/S^2)]
  have hp : (((100:ℝ)^j)^2)⁻¹ = penalty j := by
    apply mul_right_cancel₀ (show ((100:ℝ)^j)^2 ≠ 0 by positivity)
    rw [inv_mul_cancel₀ (by positivity),penalty_cancel]
  rw [hp]

theorem annuli_sum (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) :
    HasSum (fun j : ℕ => annulus ε (S*100^j) f) (action ε S f) := by
  let F (j : ℕ) := action ε (S*100^j) f
  have hF : Summable F := action_summable he ht hs hb
  have hG : Summable (fun j => F (j+1)) := (summable_nat_add_iff 1).mpr hF
  have heq (j) : annulus ε (S*100^j) f = F j - F (j+1) := by
    rw [annulus_diff he ht (by positivity) hf hb]
    unfold F
    rw [show S*100^(j+1) = 100*(S*100^j) by ring]
  simp_rw [heq]
  have hn : (∑' j, F j) - (∑' j, F (j+1)) = action ε S f := by
    rw [hF.tsum_eq_zero_add,add_sub_cancel_right]
    simp [F]
  rw [← hn]
  exact hF.hasSum.sub hG.hasSum

theorem H_series (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hs : 0 < S) {E F : Set Plane} (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ⊤)
    (Λ : ℝ) : HasSum (fun j : ℕ => ∑ _ : Fin 4, Λ * annulus ε (S*100^j) (overlap E F))
      (4*Λ*H ε S E F) := by
  have hh := (annuli_sum he ht hs (overlap_meas hE hF) (overlap_bound hE hF hm)).mul_left (4*Λ)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_assoc,H] using hh

#print axioms test_annulus
#print axioms annulus_diff
#print axioms action_summable
#print axioms annuli_sum
#print axioms H_series
end Paper1Tail.Planar
end
