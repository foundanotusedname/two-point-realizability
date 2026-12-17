import Pilot.Paper2Full.TargetKernel
import Pilot.Paper2Full.DensityControl
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-! An integrable signed potential paired against translates of the target
kernel vanishes at infinity. The integrable dominating function stays fixed. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Real
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1800000
variable {d : ℕ} {v k : Space d → ℝ} {α : ℝ}

def shiftedPair (v k : Space d → ℝ) (t : Space d) : ℝ :=
  ∫ x, v x * targetKernel k (x-t)

theorem shiftedPair_zero (v k : Space d → ℝ) :
    shiftedPair v k 0 = ∫ x, v x * targetKernel k x := by simp [shiftedPair]

theorem shiftedPair_decay (hv : Integrable v volume) (hs : Continuous k)
    (hc : HasCompactSupport k) {t : ℕ → Space d}
    (ht : Tendsto (fun n => ‖t n‖) atTop atTop) :
    Tendsto (fun n => shiftedPair v k (t n)) atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := targetKernel_bounded hs hc
  obtain ⟨K,hK,hzero⟩ := exists_compact_iff_hasCompactSupport.2 (targetKernel_compact hc)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  let F := fun n x => v x * targetKernel k (x-t n)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    hv.aestronglyMeasurable.mul ((targetKernel_continuous hs hc).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ ‖v x‖ * B := by
    apply ae_of_all
    intro x
    unfold F
    rw [norm_mul,Real.norm_eq_abs (targetKernel k (x-t n))]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (0:ℝ)) := by
    apply ae_of_all
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (‖x‖+R))] with n hn
    have hnK : x-t n ∉ K := by
      intro h
      have hl : ‖x-t n‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hR h
      have hu := norm_sub_le x (x-t n)
      rw [sub_sub_cancel] at hu
      exact (not_le_of_gt hn) (hu.trans (add_le_add le_rfl hl))
    simp [F,hzero _ hnK]
  have hh := tendsto_integral_of_dominated_convergence (fun x => ‖v x‖*B) hm
    (hv.norm.mul_const B) hdom hlim
  simpa only [F,shiftedPair,integral_zero] using hh

theorem mixed_spatial_formula (hv : Integrable v volume) (hs : Continuous k)
    (hc : HasCompactSupport k) (t : Space d) (α : ℝ) :
    (∫ u, v (t+u) * (1+α*targetKernel k u)) = (∫ u, v u) + α * shiftedPair v k t := by
  have ht : Integrable (fun u => v (t+u)) volume :=
    ((measurePreserving_add_left volume t).integrable_comp hv.aestronglyMeasurable).mpr hv
  have hkt := kernel_integrable_mul ht hs hc
  have he : (fun u => v (t+u) * (1+α*targetKernel k u)) =
      fun u => v (t+u) + α*(v (t+u)*targetKernel k u) := by funext u; ring
  have hm : (∫ u, v (t+u)*targetKernel k u) = shiftedPair v k t := by
    have hw := integral_add_left_eq_self (fun x => v x * targetKernel k (x-t)) t (μ:=volume)
    simpa only [add_sub_cancel_left,shiftedPair] using hw
  rw [he,integral_add ht (hkt.const_mul α),integral_const_mul,hm,integral_add_left_eq_self]

theorem translated_weight_finite {p : Space d → ℝ≥0∞} {D : Space d → ℝ≥0∞}
    (hp : Measurable p) (hi : (∫⁻ u, p u) ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hd : ∀ᵐ u ∂volume, D u ≤ C) (t : Space d) : (∫⁻ u, p (t+u) * D u) ≠ ∞ := by
  have ht : Measurable (fun u => p (t+u)) := hp.comp (measurable_const.add measurable_id)
  have hf : (∫⁻ u, p (t+u) * C) ≠ ∞ := by
    rw [lintegral_mul_const _ ht,lintegral_add_left_eq_self]
    exact ENNReal.mul_ne_top hi hC
  refine ne_top_of_le_ne_top hf (lintegral_mono_ae ?_)
  filter_upwards [hd] with u hu using mul_le_mul_left' hu (p (t+u))

#print axioms shiftedPair_zero
#print axioms shiftedPair_decay
#print axioms mixed_spatial_formula
#print axioms translated_weight_finite
end Paper2.Canonical
end
