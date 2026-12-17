import Pilot.Paper1Closure.Contraction

/-! The exact 3 b_n estimate in the passage to displacements. -/
open Paper1.Boxes Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} {C : Grid d → ℝ}

theorem distance_triangle {D E F : Grid d → ℝ} (hd : Summable D) (he : Summable E)
    (hf : Summable F) : (∑' h, |D h - F h|) ≤ (∑' h, |D h - E h|) + ∑' h, |E h - F h| := by
  rw [← (hd.sub he).abs.tsum_add (he.sub hf).abs]
  exact (hd.sub hf).abs.tsum_le_tsum (fun h => abs_sub_le _ _ _)
    ((hd.sub he).abs.add (he.sub hf).abs)

theorem unshifted_pair (hn : 0 < n) (C : Grid d → ℝ) (h : Grid d) :
    (∑ x : Site d n, ∑ y : Site d n, if diff x y = h then C (diff x y) else 0) /
      (n:ℝ)^d = window n h * C h := by
  let g := fun p : Site d n × Site d n => if diff p.1 p.2 = h then C h else 0
  have he (x y : Site d n) : (if diff x y = h then C (diff x y) else 0) = g (x,y) := by
    unfold g
    dsimp only
    by_cases hz : diff x y = h
    · rw [if_pos hz,if_pos hz,hz]
    · rw [if_neg hz,if_neg hz]
  simp_rw [he]
  rw [← Fintype.sum_prod_type g]
  unfold g
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((pairsAt n h).card:ℝ) * C h / (n:ℝ)^d = _
  rw [ordered_pair_card hn,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]

theorem shrink_window (hc : Summable C) (n : ℕ) :
    (∑' h, window n h * ((1-window n h)*|C h|)) ≤ boundaryLoss C n := by
  exact (window_summable (loss_summable hc n) n).tsum_le_tsum
    (fun h => mul_le_of_le_one_left (loss_bounds (C:=C) n h).1 (window_bounds n h).2)
    (loss_summable hc n)

theorem shifted_error [NeZero n] (hc : Summable C) :
    (∑' h, |projectBox (fun x y : Site d n => C (diff x y)) h - window n h * C h|) ≤
      2 * boundaryLoss C n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  let F (x y : Site d n) (h : Grid d) := shiftedWeight x y h * C (diff x y) -
    if diff x y = h then C (diff x y) else 0
  let D := fun x y : Site d n => C (diff x y)
  have he (h : Grid d) : projectBox D h - window n h * C h =
      (∑ x, ∑ y, F x y h) / (n:ℝ)^d := by
    rw [← unshifted_pair hn C h]
    simp only [projectBox,D,F,sum_sub_distrib,sub_div]
  have hz (h : Grid d) (ho : h ∉ offsets d n) : |projectBox D h - window n h * C h| = 0 := by
    rw [project_out D ho,window_zero hn ho,zero_mul,sub_zero,abs_zero]
  rw [tsum_eq_sum hz]
  simp_rw [he]
  apply (matrix_sum_bound F).trans
  let L := fun h => (1-window n h)*|C h|
  have hh (x y : Site d n) : (∑ h ∈ offsets d n, |F x y h|) = 2*L (diff x y) := by
    exact (shifted_cost x y (C (diff x y))).trans (mul_assoc _ _ _)
  simp_rw [hh,← mul_sum]
  rw [box_pair_sum hn L, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (shrink_window hc n) (by norm_num)

theorem projected_error [NeZero n] (hc : Summable C) :
    (∑' h, |projectBox (fun x y : Site d n => C (diff x y)) h - C h|) ≤ 3 * boundaryLoss C n := by
  apply (distance_triangle (project_summable _) (window_summable hc n) hc).trans
  rw [loss_eq]
  linarith [shifted_error (n:=n) hc]

theorem displacement_error [NeZero n] (hc : Summable C) (D : Site d n → Site d n → ℝ) :
    (∑' h, |projectBox D h - C h|) ≤
      (∑ x, ∑ y, |D x y - C (diff x y)|) / (n:ℝ)^d + 3 * boundaryLoss C n := by
  let E := fun x y : Site d n => C (diff x y)
  exact (distance_triangle (project_summable D) (project_summable E) hc).trans
    (add_le_add (matrix_contraction D E) (projected_error hc))

#print axioms distance_triangle
#print axioms unshifted_pair
#print axioms shrink_window
#print axioms shifted_error
#print axioms projected_error
#print axioms displacement_error
end Paper1.Closure
end
