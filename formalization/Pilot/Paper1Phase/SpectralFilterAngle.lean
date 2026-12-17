import Pilot.Paper1Phase.SpectralFilterRoots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Parameterize the spectral measure using normalized angular measure.
The principal angle recovers every point of the half-open interval. -/
open MeasureTheory Real Set
open scoped ENNReal Topology
noncomputable section
namespace Paper1Phase.Spectral

def frequency (t : ℝ) : ℂ := (Circle.exp t : ℂ)

def angleMeasure (s : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (-π) π)).withDensity (fun t => ENNReal.ofReal (s t / (2 * π)))

def spectrum (s : ℝ → ℝ) : Measure ℂ := (angleMeasure s).map frequency

theorem frequency_measurable : Measurable frequency := by
  unfold frequency
  have h : Continuous (fun t : ℝ => (Circle.exp t : ℂ)) := by
    simp only [Circle.coe_exp]
    fun_prop
  exact h.measurable

theorem spectrum_unit (s : ℝ → ℝ) : ∀ᵐ z ∂spectrum s, ‖z‖ = 1 := by
  apply (ae_map_iff frequency_measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).mpr
  exact ae_of_all _ fun t => by simp [frequency]

theorem spectrum_diffuse (s : ℝ → ℝ) : NoAtoms (spectrum s) := by
  constructor
  intro z
  rw [spectrum,Measure.map_apply frequency_measurable (measurableSet_singleton z)]
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_apply (frequency_measurable (measurableSet_singleton z))]
  apply Set.Subsingleton.measure_zero
  intro a ha b hb
  have h : (Circle.exp a : ℂ) = (Circle.exp b : ℂ) :=
    (show frequency a = z from ha.1).trans (show frequency b = z from hb.1).symm
  exact (Circle.arg_exp ha.2.1 ha.2.2).symm.trans
    ((congrArg Complex.arg h).trans (Circle.arg_exp hb.2.1 hb.2.2))

theorem spectrum_integral {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t)
    {F : ℂ → ℝ} (hf : Measurable F) :
    (∫ z, F z ∂spectrum s) = ∫ t in Ioc (-π) π, s t / (2 * π) * F (frequency t) := by
  rw [spectrum,integral_map frequency_measurable.aemeasurable hf.aestronglyMeasurable,
    angleMeasure, integral_withDensity_eq_integral_toReal_smul
      (hs.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change (ENNReal.ofReal (s t / (2 * π))).toReal • F (frequency t) = _
    rw [ENNReal.toReal_ofReal (div_nonneg (hn t) (by positivity : (0:ℝ) ≤ 2 * π)), smul_eq_mul]

theorem spectrum_energy {s : ℝ → ℝ} (hs : Measurable s) (hn : ∀ t, 0 ≤ s t) (m : ℕ) :
    (∫ z, ‖(block m z)⁻¹‖^2 ∂spectrum s) =
      ∫ t in Ioc (-π) π, (s t / ‖block m (frequency t)‖^2) / (2 * π) := by
  rw [spectrum_integral hs hn (((block_continuous m).measurable.inv).norm.pow_const 2)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    simp only [norm_inv,inv_pow,div_eq_mul_inv]
    ring

#print axioms frequency_measurable
#print axioms spectrum_unit
#print axioms spectrum_diffuse
#print axioms spectrum_integral
#print axioms spectrum_energy
end Paper1Phase.Spectral
end
