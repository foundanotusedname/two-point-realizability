import Pilot.Paper1Phase.SpectralFilter
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp

/-! The inverse spectral energy controls the finite filters in mean square. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Paper1Phase.Spectral
variable {ν : Measure ℂ} {m : ℕ}

theorem block_continuous (m : ℕ) : Continuous (block m) := by
  unfold block
  fun_prop

theorem inverseApprox_continuous (m n : ℕ) : Continuous (inverseApprox m n) := by
  unfold inverseApprox
  fun_prop

theorem spectral_error_bound (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hne : z^m ≠ 1) :
    ‖inverseApprox m n z - (block m z)⁻¹‖ ^ 2 ≤ 9 * ‖(block m z)⁻¹‖ ^ 2 := by
  have h : ‖inverseApprox m n z - (block m z)⁻¹‖ ≤ 3 * ‖(block m z)⁻¹‖ := by
    apply (norm_sub_le _ _).trans
    linarith [inverseApprox_bound n hz hne]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

theorem spectral_mean_square
    (hz : ∀ᵐ z ∂ν, ‖z‖ = 1) (hne : ∀ᵐ z ∂ν, z^m ≠ 1)
    (hi : Integrable (fun z => ‖(block m z)⁻¹‖ ^ 2) ν) :
    Tendsto (fun n => ∫ z, ‖inverseApprox m n z - (block m z)⁻¹‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  let F := fun n z => ‖inverseApprox m n z - (block m z)⁻¹‖ ^ 2
  have hm (n : ℕ) : AEStronglyMeasurable (F n) ν := by
    exact (((inverseApprox_continuous m n).measurable.sub
      (block_continuous m).measurable.inv).norm.pow_const 2).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ z ∂ν, ‖F n z‖ ≤ 9 * ‖(block m z)⁻¹‖ ^ 2 := by
    filter_upwards [hz,hne] with z hz' hne'
    rw [Real.norm_of_nonneg (show 0 ≤ F n z from sq_nonneg _)]
    exact spectral_error_bound n hz' hne'
  have hlim : ∀ᵐ z ∂ν, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hz,hne] with z hz' hne'
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      (((inverseApprox_limit hz' hne').sub_const (block m z)⁻¹).norm.pow 2)
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ:=ν) (F:=F) (f:=fun _ => (0 : ℝ))
      (fun z => 9 * ‖(block m z)⁻¹‖ ^ 2) hm (hi.const_mul 9) hb hlim)

theorem spectral_energy_limit
    (hz : ∀ᵐ z ∂ν, ‖z‖ = 1) (hne : ∀ᵐ z ∂ν, z^m ≠ 1)
    (hi : Integrable (fun z => ‖(block m z)⁻¹‖ ^ 2) ν) :
    Tendsto (fun n => ∫ z, ‖inverseApprox m n z‖ ^ 2 ∂ν) atTop
       (𝓝 (∫ z, ‖(block m z)⁻¹‖ ^ 2 ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => 4 * ‖(block m z)⁻¹‖ ^ 2)
    (fun n => ((inverseApprox_continuous m n).norm.pow 2).aestronglyMeasurable)
    (hi.const_mul 4) ?_ ?_
  · intro n
    filter_upwards [hz,hne] with z hz' hne'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (inverseApprox_bound n hz' hne') 2).trans_eq (by ring)
  · filter_upwards [hz,hne] with z hz' hne'
    exact (inverseApprox_limit hz' hne').norm.pow 2

#print axioms block_continuous
#print axioms inverseApprox_continuous
#print axioms spectral_error_bound
#print axioms spectral_mean_square
#print axioms spectral_energy_limit
end Paper1Phase.Spectral
end
