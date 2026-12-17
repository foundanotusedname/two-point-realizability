import Pilot.Paper1Phase.SpectralFilterIntegral
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! The only exceptional points for the explicit filter have zero spectral
measure. In particular, no spectral gap near the roots is required. -/
open MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
namespace Paper1Phase.Spectral
variable {ν : Measure ℂ} [NoAtoms ν] {m : ℕ}

theorem roots_null (ν : Measure ℂ) [NoAtoms ν] (hm : 0 < m) :
    ∀ᵐ z ∂ν, z^m ≠ 1 := by
  apply ae_iff.mpr
  apply measure_mono_null _ ((Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.measure_zero ν)
  intro z hz
  exact (Polynomial.mem_nthRootsFinset hm (1 : ℂ)).mpr (not_not.mp hz)

theorem spectral_filter_limits (hm : 0 < m) (hz : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hi : Integrable (fun z => ‖(block m z)⁻¹‖ ^ 2) ν) :
    Tendsto (fun n => ∫ z, ‖inverseApprox m n z - (block m z)⁻¹‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z, ‖inverseApprox m n z‖ ^ 2 ∂ν) atTop
       (𝓝 (∫ z, ‖(block m z)⁻¹‖ ^ 2 ∂ν)) :=
  ⟨spectral_mean_square hz (roots_null ν hm) hi, spectral_energy_limit hz (roots_null ν hm) hi⟩

theorem cesaro_energy_zero [IsFiniteMeasure ν] (hm : 0 < m) (hz : ∀ᵐ z ∂ν, ‖z‖ = 1) :
    Tendsto (fun n => ∫ z, ‖average n (z^m)‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  let F := fun n (z : ℂ) => ‖average n (z^m)‖ ^ 2
  have hf (n : ℕ) : AEStronglyMeasurable (F n) ν := by
    apply Continuous.aestronglyMeasurable
    unfold F average
    fun_prop
  have hb (n : ℕ) : ∀ᵐ z ∂ν, ‖F n z‖ ≤ (1 : ℝ) := by
    filter_upwards [hz] with z h
    rw [Real.norm_of_nonneg (show 0 ≤ F n z from sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (average_bound n (w:=z^m) (by rw [norm_pow,h,one_pow]))
  have hl : ∀ᵐ z ∂ν, Tendsto (fun n => F n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hz,roots_null ν hm] with z h hne
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using
      ((average_vanishes (by rw [norm_pow,h,one_pow]) hne).norm.pow 2)
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ:=ν) (F:=F) (f:=fun _ => (0 : ℝ))
      (fun _ => (1 : ℝ)) hf (integrable_const _) hb hl)

#print axioms roots_null
#print axioms spectral_filter_limits
#print axioms cesaro_energy_zero
end Paper1Phase.Spectral
end
