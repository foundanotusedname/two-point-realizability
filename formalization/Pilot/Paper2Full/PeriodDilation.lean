import Mathlib

/-!
# Stability of compactly supported tests under small changes of scale

Paper 2, last paragraph of the diagonal selection argument. The comparison
uses a single continuous compactly supported function of the same order.
Its support is independent of the accuracy of the comparison.
-/

open Set Filter Topology
noncomputable section
namespace Paper2.Period

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem dilation_window {f : E → ℝ} (hs : HasCompactSupport f) :
    ∃ K : Set E, IsCompact K ∧ ∀ a ∈ Icc (1/2 : ℝ) 2, ∀ x ∉ K, f (a • x) = 0 := by
  let A := Icc (1/2 : ℝ) 2
  let R (p : ℝ × E) := p.1⁻¹ • p.2
  have hc : ContinuousOn R (A ×ˢ tsupport f) := by
    apply ContinuousOn.smul _ continuous_snd.continuousOn
    exact continuous_fst.continuousOn.inv₀ (fun p hp => ne_of_gt (lt_of_lt_of_le
      (show (0 : ℝ) < 1/2 by norm_num) hp.1.1))
  refine ⟨_,(isCompact_Icc.prod hs).image_of_continuousOn hc,?_⟩
  intro a ha x hx
  by_contra hn
  have ha0 : a ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) ha.1)
  exact hx ⟨(a,a • x),⟨ha,subset_tsupport f hn⟩,inv_smul_smul₀ ha0 x⟩

theorem dilation_majorant {f : E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ H : E → ℝ, Continuous H ∧ HasCompactSupport H ∧ (∀ x, 0 ≤ H x) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in 𝓝 1, HasCompactSupport (fun x => f (a • x)) ∧
        ∀ x, |f (a • x) - f x| ≤ H x * δ := by
  obtain ⟨K,hK,hz⟩ := dilation_window hs
  obtain ⟨H,hH,_,hsH,hp⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  refine ⟨H,H.continuous,hsH,fun x => (hp x).1,?_⟩
  intro δ hd
  let B : Set (ℝ × E) := {p | |f (p.1 • p.2) - f p.2| < δ}
  have ho : IsOpen B := isOpen_lt ((hf.comp (continuous_fst.smul continuous_snd)).sub
    (hf.comp continuous_snd)).abs continuous_const
  have hsub : ({1} : Set ℝ) ×ˢ K ⊆ B := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    have h : a = 1 := ha
    simpa [B,h] using hd
  obtain ⟨U,V,hu,_,h1,hv,h⟩ := generalized_tube_lemma isCompact_singleton hK ho hsub
  have hmid : Icc (1/2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hu.mem_nhds (h1 rfl),hmid] with a ha hmid'
  constructor
  · apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hz a hmid' x hn))
      hK.isClosed
  intro x
  by_cases hx : x ∈ K
  · have hle : |f (a • x) - f x| < δ := @h (a,x) ⟨ha,hv hx⟩
    have hone : H x = (1 : ℝ) := hH hx
    rw [hone, one_mul]
    exact hle.le
  · have hfx : f x = 0 := by simpa using hz 1 (by constructor <;> norm_num) x hx
    rw [hz a hmid' x hx,hfx,sub_self,abs_zero]
    exact mul_nonneg (hp x).1 hd.le

theorem limit_of_dilated_tests {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    {f : E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (L M : ℕ → (E → ℝ) → ℝ) {b : ℝ} (hl : Tendsto (fun n => L n f) atTop (𝓝 b))
    (hm : ∀ H : E → ℝ, Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      ∃ c : ℝ, Tendsto (fun n => M n H) atTop (𝓝 c))
    (he : ∀ (n : ℕ) (H : E → ℝ), Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      HasCompactSupport (fun x => f (a n • x)) → ∀ δ : ℝ, 0 < δ →
        (∀ x, |f (a n • x) - f x| ≤ H x * δ) →
          |L n (fun x => f (a n • x)) - L n f| ≤ M n H * δ) :
    Tendsto (fun n => L n (fun x => f (a n • x))) atTop (𝓝 b) := by
  obtain ⟨H,hH,sH,pH,hnear⟩ := dilation_majorant hf hs
  obtain ⟨c,hc⟩ := hm H hH sH pH
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := |c| + 1
  have hC : 0 < C := by unfold C; positivity
  have hcC : c < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  let δ := ε / 2 / C
  have hd : 0 < δ := by unfold δ; positivity
  have heq : C * δ = ε / 2 := mul_div_cancel₀ _ hC.ne'
  filter_upwards [hc.eventually (gt_mem_nhds hcC),ha.eventually (hnear δ hd),
    Metric.tendsto_nhds.mp hl (ε/2) (by positivity)] with n hn hfn hbn
  change M n H < C at hn
  have h1 := (he n H hH sH pH hfn.1 δ hd hfn.2).trans (mul_le_mul_of_nonneg_right hn.le hd.le)
  rw [heq] at h1
  rw [Real.dist_eq] at hbn ⊢
  exact (abs_sub_le _ (L n f) _).trans_lt (by linarith only [h1,hbn])

#print axioms dilation_window
#print axioms dilation_majorant
#print axioms limit_of_dilated_tests

end Paper2.Period
