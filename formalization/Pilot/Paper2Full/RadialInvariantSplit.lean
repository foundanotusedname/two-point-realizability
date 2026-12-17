import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! Normalizing restrictions at invariant events preserves stationarity.
The two restrictions give an exact affine decomposition, including for
unbounded nonnegative observables of finite expectation. -/
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω}

def eventLaw (P : Measure Ω) (A : Set Ω) : Measure Ω := (P A)⁻¹ • P.restrict A

theorem event_stationary {T : Ω → Ω} (hm : Measurable T) (hp : P.map T = P)
    (ha : MeasurableSet A) (hi : T ⁻¹' A =ᵐ[P] A) :
    (eventLaw P A).map T = eventLaw P A := by
  have he : (P.restrict A).map T = P.restrict A := by
    calc
      _ = (P.restrict (T ⁻¹' A)).map T := by rw [Measure.restrict_congr_set hi]
      _ = P.restrict A := by rw [← Measure.restrict_map hm ha,hp]
  ext B hb
  rw [eventLaw,Measure.map_apply hm hb,Measure.smul_apply,Measure.smul_apply,
    ← Measure.map_apply hm hb,he]

theorem invariant_complement {T : Ω → Ω} (hi : T ⁻¹' A =ᵐ[P] A) :
    T ⁻¹' Aᶜ =ᵐ[P] Aᶜ := by
  filter_upwards [hi] with ω hω
  exact propext (not_congr (Iff.of_eq hω))

variable [IsProbabilityMeasure P]

theorem event_probability (h : P A ≠ 0) : IsProbabilityMeasure (eventLaw P A) := by
  constructor
  rw [eventLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem event_restore (h : P A ≠ 0) : P A • eventLaw P A = P.restrict A := by
  rw [eventLaw,smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

theorem event_decomposition (ha : MeasurableSet A) (h : P A ≠ 0) (hc : P Aᶜ ≠ 0) :
    P A • eventLaw P A + P Aᶜ • eventLaw P Aᶜ = P := by
  rw [event_restore h,event_restore hc,Measure.restrict_add_restrict_compl ha]

omit [IsProbabilityMeasure P] in
theorem event_unequal (ha : MeasurableSet A) (hc : P Aᶜ ≠ 0) : eventLaw P A ≠ P := by
  intro he
  apply hc
  calc
    _ = eventLaw P A Aᶜ := by rw [he]
    _ = 0 := by simp [eventLaw,Measure.restrict_apply ha.compl]

theorem event_weights (ha : MeasurableSet A) (h : P A ≠ 0) (hc : P Aᶜ ≠ 0) :
    0 < (P A).toReal ∧ 0 < (P Aᶜ).toReal ∧ (P A).toReal + (P Aᶜ).toReal = 1 := by
  refine ⟨ENNReal.toReal_pos h (measure_ne_top _ _),ENNReal.toReal_pos hc (measure_ne_top _ _),?_⟩
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_add_measure_compl ha,measure_univ,ENNReal.toReal_one]

theorem event_integral (ha : MeasurableSet A) (h : P A ≠ 0) (hc : P Aᶜ ≠ 0)
    {F : Ω → ℝ} (hf : Integrable F P) :
    (P A).toReal * (∫ x, F x ∂eventLaw P A) + (P Aᶜ).toReal * (∫ x, F x ∂eventLaw P Aᶜ) =
      ∫ x, F x ∂P := by
  change (P A).toReal • (∫ x, F x ∂eventLaw P A) + (P Aᶜ).toReal • (∫ x, F x ∂eventLaw P Aᶜ) = _
  rw [← integral_smul_measure,
    ← integral_smul_measure,event_restore h,event_restore hc]
  rw [← integral_add_measure hf.restrict hf.restrict,Measure.restrict_add_restrict_compl ha]

theorem event_nonnegative_integral (ha : MeasurableSet A) (h : P A ≠ 0) (hc : P Aᶜ ≠ 0)
    {F : Ω → ℝ≥0∞} (hf : (∫⁻ x, F x ∂P) ≠ ∞) :
    (P A).toReal * (∫⁻ x, F x ∂eventLaw P A).toReal +
      (P Aᶜ).toReal * (∫⁻ x, F x ∂eventLaw P Aᶜ).toReal = (∫⁻ x, F x ∂P).toReal := by
  have hl : (∫⁻ x, F x ∂P.restrict A) ≠ ∞ :=
    ne_top_of_le_ne_top hf (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hr : (∫⁻ x, F x ∂P.restrict Aᶜ) ≠ ∞ :=
    ne_top_of_le_ne_top hf (lintegral_mono' Measure.restrict_le_self le_rfl)
  have e (B : Set Ω) : (P B).toReal * (∫⁻ x, F x ∂eventLaw P B).toReal =
      (∫⁻ x, F x ∂(P B • eventLaw P B)).toReal := by
    rw [lintegral_smul_measure,smul_eq_mul,ENNReal.toReal_mul]
  rw [e A,e Aᶜ,event_restore h,event_restore hc,← ENNReal.toReal_add hl hr,
    ← lintegral_add_measure,Measure.restrict_add_restrict_compl ha]

#print axioms event_stationary
#print axioms invariant_complement
#print axioms event_probability
#print axioms event_restore
#print axioms event_decomposition
#print axioms event_unequal
#print axioms event_weights
#print axioms event_integral
#print axioms event_nonnegative_integral
end Paper2.Selection
end
