import Pilot.Paper2Full.SaturationMissing

/-! Quantitative transfer from template copies to their saturated subsets.
The disagreement region is covered by one read window per missing site. -/
open Set MeasureTheory Metric Filter Matrix
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1500000
variable {d m : ℕ} {X Y : Set (Fin d → ℝ)} {r M : ℝ}

def spatial (f : (Fin d → ℝ) → ℝ) (n : ℕ) :=
  (∫ x in cube d n, f x ∂volume) / (2 * radius n)^d

theorem disagreement {n : ℕ} (hs : X ⊆ Y) {x : Fin d → ℝ} (hx : x ∈ cube d n)
    (h : ∀ y ∈ missing X Y n r, x ∉ closedBall y r) :
    X ∩ closedBall x r = Y ∩ closedBall x r := by
  refine subset_antisymm (inter_subset_inter_left _ hs) ?_
  rintro y ⟨hy,hy'⟩
  refine ⟨?_,hy'⟩
  by_contra hh
  have hb : dist y 0 ≤ radius n + r := by
    rw [add_comm]
    exact (dist_triangle y x 0).trans (add_le_add (mem_closedBall.mp hy') (mem_closedBall.mp hx))
  exact h y ⟨⟨hy,hh⟩,mem_closedBall.mpr hb⟩ (mem_closedBall.mpr
    ((dist_comm x y).trans_le (mem_closedBall.mp hy')))

theorem spatial_bound (n : ℕ) (hr : 0 ≤ r) (hm : 0 ≤ M) (hs : X ⊆ Y)
    (hf : (missing X Y n r).Finite) (f g : (Fin d → ℝ) → ℝ)
    (hi : IntegrableOn f (cube d n) volume) (hj : IntegrableOn g (cube d n) volume)
    (hfg : ∀ x, |f x| ≤ M ∧ |g x| ≤ M)
    (hloc : ∀ x, X ∩ closedBall x r = Y ∩ closedBall x r → f x = g x) :
    |spatial f n - spatial g n| ≤
      2 * M * (2*r)^d * (((missing X Y n r).ncard : ℝ) / (2 * radius n)^d) := by
  let s := hf.toFinset
  let A := ⋃ y ∈ s, closedBall y r
  have hA : IsCompact A := s.isCompact_biUnion fun y _ => isCompact_closedBall y r
  have hvol : volume.real A ≤ (s.card : ℝ) * (2*r)^d := by
    refine (measureReal_biUnion_finset_le (μ := volume) s (fun y => closedBall y r)).trans ?_
    simp only [measureReal_def,Real.volume_pi_closedBall _ hr,Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*r)^d),Finset.sum_const,nsmul_eq_mul,le_refl]
  have he : (∫ x in cube d n, f x - g x ∂volume) = ∫ x in cube d n ∩ A, f x - g x ∂volume := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_closedBall inter_subset_left ?_
    intro x hx
    refine sub_eq_zero.mpr (hloc x (disagreement hs hx.1 ?_))
    exact fun y hy hy' => hx.2 ⟨hx.1,mem_iUnion₂.mpr ⟨y,hf.mem_toFinset.mpr hy,hy'⟩⟩
  have hbound : ‖∫ x in cube d n ∩ A, f x - g x ∂volume‖ ≤ 2 * M * volume.real (cube d n ∩ A) := by
    refine norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono inter_subset_right) hA.measure_lt_top) ?_
    intro x _
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [(hfg x).1,(hfg x).2]
  have h0 := radius_pos n
  rw [spatial,spatial,← sub_div,← integral_sub hi hj,he,abs_div,
    abs_of_pos (by positivity : 0 < (2 * radius n)^d),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.norm_eq_abs,Set.ncard_eq_toFinset_card _ hf]
  refine hbound.trans ((mul_le_mul_of_nonneg_left
    ((measureReal_mono inter_subset_right hA.measure_lt_top.ne).trans hvol) (by positivity : 0 ≤ 2*M)).trans ?_)
  dsimp only [s]
  exact le_of_eq (by ring)

theorem spatial_difference [Nonempty (Fin d)] {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ} {k : ℕ → ℕ}
    (hv : generic V) (hq : Qᵀ * Q = 1) (ht : X ⊆ copySet V Q b) (hk : StrictMono k)
    (hlim : Tendsto (fun i => proportion X (k i)) atTop (𝓝 (density V)))
    (hr : 0 ≤ r) (hm : 0 ≤ M) (f g : (Fin d → ℝ) → ℝ)
    (hi : ∀ n, IntegrableOn f (cube d n) volume) (hj : ∀ n, IntegrableOn g (cube d n) volume)
    (hfg : ∀ x, |f x| ≤ M ∧ |g x| ≤ M)
    (hloc : ∀ x, X ∩ closedBall x r = copySet V Q b ∩ closedBall x r → f x = g x) :
    Tendsto (fun i => spatial f (k i) - spatial g (k i)) atTop (𝓝 0) := by
  have h := (missing_zero hv hq ht hk hlim hr).const_mul (2 * M * (2*r)^d)
  rw [mul_zero] at h
  refine squeeze_zero_norm (fun i => ?_) h
  rw [Real.norm_eq_abs]
  exact spatial_bound _ hr hm ht ((copy_finite hv hq b _).subset fun _ hx =>
    ⟨hx.1.1,hx.2⟩) f g (hi _) (hj _) hfg hloc

#print axioms disagreement
#print axioms spatial_bound
#print axioms spatial_difference
end Paper2.Saturation
end
