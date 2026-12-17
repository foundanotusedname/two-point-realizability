import Pilot.Paper1Tail.PlanarCandidate

/-! A quantitative lower bound for any triple within δR of three ideal
targets at scale 2R. The single interval [2R, (2+δ)R) suffices. -/
open MeasureTheory Set Metric Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {R ε δ : ℝ} {x : Plane} {y : Triangle}

theorem target_distance (hr : 0 < R) (hd : 0 < δ)
    (hy : ∀ i, dist (y i) (x + (2*R) • equilateral i) ≤ δ * R)
    {r : ℝ} (h : r ∈ Ico (2*R) ((2+δ)*R)) : normalized x r y ∈ ball equilateral δ := by
  rw [mem_ball,dist_pi_lt_iff hd]
  intro i
  have hr' : 0 < r := by linarith [h.1]
  have he : dist (x + (2*R) • equilateral i) (x + r • equilateral i) = r - 2*R := by
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,equilateral_norm,mul_one,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h.1)]
    ring
  have hl : dist (y i) (x + r • equilateral i) < δ*r := by
    refine (dist_triangle _ (x + (2*R) • equilateral i) _).trans_lt ?_
    rw [he]
    nlinarith [h.1,h.2,hy i,mul_le_mul_of_nonneg_left h.1 hd.le]
  have hx : normalized x r y i - equilateral i = r⁻¹ • (y i - (x + r • equilateral i)) := by
    rw [normalized,← sub_sub,smul_sub,smul_sub,smul_sub,inv_smul_smul₀ hr'.ne']
  rw [dist_eq_norm,hx,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr'),← dist_eq_norm,
    ← div_eq_inv_mul,div_lt_iff₀ hr']
  exact hl

theorem candidate_lower (hr : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1) (he : δ ≤ ε)
    (hy : ∀ i, dist (y i) (x + (2*R) • equilateral i) ≤ δ * R) :
    δ * height ε / (3^9 * R^8) ≤ candidate ε R x y := by
  let A := Ico (2*R) ((2+δ)*R)
  have ha : A ⊆ Ico R (100*R) := Ico_subset_Ico (by linarith) (by nlinarith)
  have hi := cost_int ε hr x y
  have hp : 0 ≤ᵐ[volume.restrict (Ico R (100*R))] cost ε x y := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r h
    exact (cost_bounds ε hr x y h.1).1
  have h₀ : 0 ≤ height ε := by unfold height; positivity
  have hc (r) (h : r ∈ A) : ((3*R)^9)⁻¹ * height ε ≤ cost ε x y r := by
    have hu := tube_contains ε (ball_subset_ball he (target_distance hr hd hy h))
    have h₁ : r ≤ 3*R := by nlinarith [h.2]
    have h₂ : 0 < r := hr.trans_le (ha h).1
    rw [cost,density,indicator_of_mem hu]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h₂.le h₁ 9)) h₀
  refine le_trans ?_ (setIntegral_mono_set hi hp (Filter.Eventually.of_forall fun r (h : r ∈ A) => ha h))
  refine le_trans ?_ (setIntegral_ge_of_const_le measurableSet_Ico measure_Ico_lt_top.ne hc (hi.mono_set ha))
  change δ * height ε / (3^9 * R^8) ≤ ((3*R)^9)⁻¹ * height ε * volume.real (Ico (2*R) ((2+δ)*R))
  rw [Real.volume_real_Ico_of_le (by nlinarith : 2*R ≤ (2+δ)*R)]
  apply le_of_eq
  field_simp
  ring

#print axioms target_distance
#print axioms candidate_lower
end Paper1Tail.Planar
end
