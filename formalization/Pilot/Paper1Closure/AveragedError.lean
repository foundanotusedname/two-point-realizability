import Pilot.Paper1Closure.ErrorRate

/-! Combine two contributions from full boxes with the residual contribution.
All norms are absolute sums on the entire lattice. The full-box term is
already averaged over all positions before taking the absolute values. -/
open Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {φ η t : ℝ} {C F X R : Grid d → ℝ}

theorem mixture_point (ht : 0 ≤ t) (ht' : t ≤ 1) (f x r c : ℝ) :
    |(1-t)*(f+x)+r-c| ≤ (1-t)*|f-c| + (1-t)*|x| + |r| + t*|c| := by
  rw [show (1-t)*(f+x)+r-c = (1-t)*(f-c)+(1-t)*x+r+(-t*c) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (-t),abs_neg,abs_of_nonneg ht]
  refine add_le_add ?_ le_rfl
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht')] using abs_add_le ((1-t)*(f-c)) ((1-t)*x)

theorem mixture_norm (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : Summable C) (hf : Summable F)
    (hx : Summable X) (hr : Summable R) :
    (∑' z, |(1-t)*(F z + X z)+R z-C z|) ≤ (1-t)*(∑' z, |F z-C z|) +
      (1-t)*(∑' z, |X z|) + (∑' z, |R z|) + t*(∑' z, |C z|) := by
  have h1 := ((hf.sub hc).abs.mul_left (1-t))
  have h2 := hx.abs.mul_left (1-t)
  have h3 := hr.abs
  have h4 := hc.abs.mul_left t
  have hL := ((((hf.add hx).mul_left (1-t)).add hr).sub hc).abs
  have h := hL.tsum_le_tsum (fun z => mixture_point ht ht' (F z) (X z) (R z) (C z))
    (((h1.add h2).add h3).add h4)
  rw [((h1.add h2).add h3).tsum_add h4,(h1.add h2).tsum_add h3,h1.tsum_add h2,
    tsum_mul_left,tsum_mul_left,tsum_mul_left] at h
  exact h

theorem mixture_error (hp : 0 < φ) (hq : φ < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : t ≤ η)
    (hc : Summable C) (hf : Summable F) (hx : Summable X) (hr : Summable R)
    (hF : (∑' z, |F z - C z|) ≤ 3*boundaryLoss C n +
      4/min φ (1-φ) * Real.sqrt ((∑' z, |C z|)*delta C n) + delta C n +
      2*Real.sqrt (delta C n/(n:ℝ)^d))
    (hX : (∑' z, |X z|) ≤ 1/(3*(n:ℝ)))
    (hR : (∑' z, |R z|) ≤ t*(2*(φ*(1-φ)))) :
    (∑' z, |(1-t)*(F z + X z)+R z-C z|) ≤ error φ C n η := by
  apply (mixture_norm ht ht' hc hf hx hr).trans
  have h1 := mul_nonneg ht (tsum_nonneg fun z => abs_nonneg (F z-C z))
  have h2 := mul_nonneg ht (tsum_nonneg fun z => abs_nonneg (X z))
  have h3 := mul_le_mul_of_nonneg_right hη (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (mul_nonneg hp.le (sub_nonneg.mpr hq.le))) (tsum_nonneg fun z => abs_nonneg (C z)))
  unfold error
  dsimp only
  linarith

#print axioms mixture_point
#print axioms mixture_norm
#print axioms mixture_error
end Paper1.Closure
end
