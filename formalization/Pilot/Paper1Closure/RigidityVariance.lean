import Pilot.Paper1Closure.RigidityAnnuli

/-! Variance of the averaged cutoff, for any law realizing the prescribed moments. -/
open MeasureTheory Finset Filter Topology Paper1Full.Resampling Paper1Full.RiskSummability
open scoped Classical
noncomputable section
namespace Paper1.Closure.Rigidity
variable {C : Grid 2 → ℝ} {φ : ℝ} {μ : Measure (Field 2)} {n b : ℕ} {H : Finset (Grid 2)}

def centeredCut (φ : ℝ) (b n : ℕ) := test φ (cover b n) (averagedCut b n)

theorem variance_decay (hμ : BinaryLaw φ C μ) (hH : H ⊆ box 2 b)
    (hc : ∀ h, h ∉ H → C h = 0) (hz : (∑' h, C h) = 0) (hn : 0 < n) :
    (∫ ω, (centeredCut φ b n ω)^2 ∂μ) ≤ ((1/2:ℝ)*(∑ h ∈ H, |C h|)*(49*(b:ℝ)^2)) / n := by
  have ha (x : Grid 2) (hx : x ∉ cover b n) : averagedCut b n x = 0 :=
    (cut_beyond hx (h:=0) (by simp [height])).2
  have hb (h : Grid 2) (hh : h ∈ H) (x : Grid 2) (hx : x ∉ cover b n) :
      averagedCut b n (x+h) = 0 := (cut_beyond hx ((height_box h b).mp (hH hh))).1
  unfold centeredCut
  rw [energy_variance hμ ha hb hc hz,mul_assoc,mul_div_assoc,mul_div_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun h hh => ?_
  exact mul_le_mul (neg_le_abs (C h)) (cut_energy _ hn ((height_box h b).mp (hH hh)))
    (sum_nonneg fun _ _ => sq_nonneg _) (abs_nonneg _)

theorem variance_zero (hμ : BinaryLaw φ C μ) (hH : H ⊆ box 2 b)
    (hc : ∀ h, h ∉ H → C h = 0) (hz : (∑' h, C h) = 0) :
    Tendsto (fun n : ℕ => ∫ ω, (centeredCut φ b n ω)^2 ∂μ) atTop (𝓝 0) := by
  let B := (1/2:ℝ)*(∑ h ∈ H, |C h|)*(49*(b:ℝ)^2)
  have ht : Tendsto (fun n : ℕ => B/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact variance_decay hμ hH hc hz hn

#print axioms centeredCut
#print axioms variance_decay
#print axioms variance_zero
end Paper1.Closure.Rigidity
end
