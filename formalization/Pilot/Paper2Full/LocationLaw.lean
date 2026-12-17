import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Normalization, absolute continuity and likelihood of location measures. -/
open MeasureTheory Set Real
open scoped ENNReal NNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MeasurableSpace E] {m : Measure E} {l : E → ℝ} {s t : ℝ≥0} {ρ : ℝ}

def location (m : Measure E) (l : E → ℝ) (s : ℝ≥0) :=
  m.withDensity fun x => ENNReal.ofReal (l x / (s:ℝ))

theorem location_mass (m : Measure E) (l : E → ℝ) (hs : 0 < s) {B : Set E} (hb : MeasurableSet B) :
    (∫⁻ x in B, ENNReal.ofReal (l x) ∂m) = (s:ℝ≥0∞)*location m l s B := by
  have hs' : 0 < (s:ℝ) := hs
  rw [location,withDensity_apply _ hb]
  simp_rw [ENNReal.ofReal_div_of_pos hs',ENNReal.ofReal_coe_nnreal]
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_congr fun _ => (ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.mpr hs.ne') ENNReal.coe_ne_top).symm

theorem location_prob (hs : 0 < s) (hl : Integrable l m) (hp : ∀ x, 0 ≤ l x)
    (he : (∫ x, l x ∂m) = (s:ℝ)) : IsProbabilityMeasure (location m l s) := by
  have hm := location_mass m l hs MeasurableSet.univ
  rw [Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hl (ae_of_all _ hp),
    he,ENNReal.ofReal_coe_nnreal] at hm
  constructor
  exact (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr hs.ne') ENNReal.coe_ne_top).mp
    (by rw [← hm,mul_one])

theorem location_diffuse [NoAtoms m] (l : E → ℝ) (s : ℝ≥0) : NoAtoms (location m l s) := by
  constructor
  intro x
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton x)

def locLog (ρ : ℝ) (s t : ℝ≥0) (l : E → ℝ) (x : E) :=
  log (l x / ρ) - log ((s:ℝ) / t)

theorem locLog_meas (ρ : ℝ) (s t : ℝ≥0) (hl : Measurable l) : Measurable (locLog ρ s t l) :=
  (hl.div_const ρ).log.sub_const _

theorem location_tilt (m : Measure E) (hs : 0 < s) (ht : 0 < t) (hr : 0 < ρ)
    (hl : Measurable l) (hp : ∀ x, 0 < l x) :
    location m l s = (location m (fun _ => ρ) t).withDensity
      (fun x => ENNReal.ofReal (exp (locLog ρ s t l x))) := by
  have hs' : 0 < (s:ℝ) := hs
  have ht' : 0 < (t:ℝ) := ht
  unfold location
  rw [← withDensity_mul _ measurable_const (locLog_meas ρ s t hl).exp.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply,locLog,exp_sub,exp_log (div_pos (hp _) hr),exp_log (div_pos hs' ht'),
    ← ENNReal.ofReal_mul (div_pos hr ht').le]
  congr 1
  field_simp
  ring

#print axioms location
#print axioms location_mass
#print axioms location_prob
#print axioms location_diffuse
#print axioms locLog
#print axioms locLog_meas
#print axioms location_tilt
end Paper2.Rare
end
