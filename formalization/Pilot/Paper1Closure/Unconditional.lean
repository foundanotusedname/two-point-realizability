import Pilot.Paper1Closure.CombinedRows

/-! Keep the crossing term as an unconditional integral. No division by
the probability of landing in a retained box is needed. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Closure.Tiling Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ η : ℝ} {C : Grid d → ℝ} {μ : Measure (Field d)}

theorem triangle_rows {F X R : Grid d → ℝ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : Summable C) (hf : Summable F) (hx : Summable X) (hr : Summable R) :
    (∑' y, |(1-t)*F y + X y + R y - C y|) ≤
      (∑' y, |F y-C y|) + (∑' y, |X y|) + (∑' y, |R y|) + t*(∑' y, |C y|) := by
  have hs := ((((hf.mul_left (1-t)).add hx).add hr).sub hc).abs
  have hk := (((hf.sub hc).abs.add hx.abs).add hr.abs).add (hc.abs.mul_left t)
  rw [← tsum_mul_left,← (hf.sub hc).abs.tsum_add hx.abs,
    ← ((hf.sub hc).abs.add hx.abs).tsum_add hr.abs,
    ← (((hf.sub hc).abs.add hx.abs).add hr.abs).tsum_add (hc.abs.mul_left t)]
  apply hs.tsum_le_tsum _ hk
  intro y
  change |(1-t)*F y + X y + R y - C y| ≤ |F y-C y|+|X y|+|R y|+t*|C y|
  rw [show (1-t)*F y+X y+R y-C y = (1-t)*(F y-C y)+X y+R y+(-t*C y) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht')]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht)
  · rw [abs_mul,abs_neg,abs_of_nonneg ht]

variable [NeZero n]

theorem unconditional_error (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (hn : 0 < n)
    (hscale : 8/min φ (1-φ) ≤ (n:ℝ)) (hμ : BinaryLaw φ C μ) (hc : Summable C)
    (hz : (∑' h,C h) = 0) (X R : Grid d → ℝ) (hx : Summable X) (hr : Summable R)
    (hη : (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w} ≤ η)
    (hX : (∑' z, |X z|) ≤ 1/(3*(n:ℝ)))
    (hR : (∑' z, |R z|) ≤ (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w} * (2*(φ*(1-φ)))) :
    (∑' z, |retained μ φ hn r z + X z + R z - C z|) ≤ error φ C n η := by
  let t := (tapeLaw d).real {w | inSpill (min φ (1-φ)) n r w}
  have ht : 0 ≤ t := measureReal_nonneg
  have ht' : t ≤ 1 := le_trans (measureReal_mono (Set.subset_univ _))
    (measureReal_univ_eq_one (μ:=tapeLaw d)).le
  simp_rw [retained_formula]
  refine (triangle_rows ht ht' hc (full_summable μ φ) hx hr).trans ?_
  have hB := FlowInput.true_box_bound hd hp hq hscale hμ hc hz
  have hv := mul_nonneg hp.le (sub_nonneg.mpr hq.le)
  have hL := tsum_nonneg (fun z => abs_nonneg (C z))
  have he := mul_le_mul_of_nonneg_right hη (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv) hL)
  unfold error
  dsimp only
  change (∑' z, |R z|) ≤ t*(2*(φ*(1-φ))) at hR
  change t*(2*(φ*(1-φ))+(∑' z, |C z|)) ≤ _ at he
  linarith only [hB,hX,hR,he]

#print axioms triangle_rows
#print axioms unconditional_error
end Paper1.Closure.Refined
end
