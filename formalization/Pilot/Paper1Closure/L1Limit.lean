import Pilot.Paper1Closure.BinaryLimit

/-! The class of hyperuniform binary covariances is closed for the
absolute-sum norm. The density is fixed throughout the limit. -/
open MeasureTheory Filter Topology Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d : ℕ} {φ : ℝ} {C : Grid d → ℝ}

theorem point_bound {D : Grid d → ℝ} (hd : Summable D) (hc : Summable C) (z : Grid d) :
    |D z - C z| ≤ ∑' h, |D h - C h| :=
  ((hd.sub hc).abs).le_tsum z (fun _ _ => abs_nonneg _)

theorem mass_bound {D : Grid d → ℝ} (hd : Summable D) (hc : Summable C)
    (hz : (∑' h, D h) = 0) : |∑' h, C h| ≤ ∑' h, |D h - C h| := by
  have h := norm_tsum_le_tsum_norm (hd.sub hc).norm
  rw [hd.tsum_sub hc,hz,zero_sub,norm_neg,Real.norm_eq_abs] at h
  simpa only [Real.norm_eq_abs] using h

theorem closed_hyperuniform (hc : Summable C)
    (h : ∀ ε : ℝ, 0 < ε → ∃ D : Grid d → ℝ, Hyperuniform φ D ∧ (∑' z, |D z - C z|) < ε) :
    Hyperuniform φ C := by
  have hz : (∑' z, C z) = 0 := by
    by_contra hn
    obtain ⟨D,hD,he⟩ := h _ (abs_pos.mpr hn)
    exact (not_lt_of_ge (mass_bound hD.1 hc hD.2.1)) he
  have hseq (n : ℕ) := h (1/((n:ℝ)+1)) (by positivity)
  choose D hD he using hseq
  choose μ hμ using (fun n => (hD n).2.2)
  refine ⟨hc,hz,binary_limit D μ hμ ?_⟩
  intro z
  rw [Metric.tendsto_nhds]
  intro ε hε
  have heps := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  filter_upwards [heps] with n hn
  rw [Real.dist_eq]
  exact lt_trans (lt_of_le_of_lt (point_bound (hD n).1 hc z) (he n)) hn

#print axioms point_bound
#print axioms mass_bound
#print axioms closed_hyperuniform
end Paper1.Closure
end
