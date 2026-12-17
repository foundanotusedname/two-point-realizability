import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A strictly separating bounded exponential test for arbitrary distinct
probability laws. Zero and unit event probabilities are allowed. -/
open MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]

theorem log_mgf_gap {p q : ℝ} (hne : p ≠ q) :
    ∃ t : ℝ, 0 < p*t - log (q*exp t + (1-q)) := by
  let f := fun t : ℝ => p*t - log (q*exp t + (1-q))
  have hd : HasDerivAt f (p-q) 0 := by
    have hh := (((Real.hasDerivAt_exp (0:ℝ)).const_mul q).add_const (1-q)).log (by simp)
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).const_mul p).sub hh
  by_contra! h
  have hm : IsLocalMax f 0 := Filter.Eventually.of_forall (fun t => by
    change f t ≤ f 0
    have he : f 0 = 0 := by simp [f]
    rw [he]
    exact h t)
  exact hne (sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd))

def eventTest (A : Set X) (q t : ℝ) (x : X) : ℝ :=
  A.indicator (fun _ => t) x - log (q*exp t + (1-q))

theorem event_integral (P : Measure X) [IsProbabilityMeasure P] {A : Set X} (ha : MeasurableSet A)
    (q t : ℝ) : Integrable (eventTest A q t) P ∧
    (∫ x, eventTest A q t x ∂P) = P.real A * t - log (q*exp t + (1-q)) := by
  have hi := (integrable_const (μ:=P) t).indicator ha
  refine ⟨hi.sub (integrable_const _),?_⟩
  unfold eventTest
  rw [integral_sub hi (integrable_const _),integral_indicator_const _ ha,integral_const]
  simp

theorem event_exponential (Q : Measure X) [IsProbabilityMeasure Q] {A : Set X}
    (ha : MeasurableSet A) (t : ℝ) :
    Integrable (fun x => exp (eventTest A (Q.real A) t x)) Q ∧
    (∫ x, exp (eventTest A (Q.real A) t x) ∂Q) = 1 := by
  let q := Q.real A
  let c := q*exp t + (1-q)
  have hq : 0 ≤ q := measureReal_nonneg
  have hc : 0 < c := by
    rcases hq.eq_or_lt with h|h
    · simp [c,← h]
    exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _)) (sub_nonneg.mpr measureReal_le_one)
  have eq : (fun x => exp (eventTest A (Q.real A) t x)) =
      (fun x => (A.indicator (fun _ => exp t - 1) x + 1) / c) := by
    funext x
    change exp (A.indicator (fun _ => t) x - log c) = _
    rw [exp_sub,exp_log hc]
    by_cases hx : x ∈ A <;> simp [hx]
  have hi := (integrable_const (μ:=Q) (exp t-1)).indicator ha
  rw [eq]
  refine ⟨(hi.add (integrable_const _)).div_const _,?_⟩
  rw [integral_div,integral_add hi (integrable_const _), integral_indicator_const _ ha,integral_const]
  apply (div_eq_iff hc.ne').mpr
  simp [c,q]
  ring

theorem separating_event (hne : P ≠ Q) :
    ∃ (A : Set X) (t : ℝ), MeasurableSet A ∧
      0 < P.real A * t - log (Q.real A*exp t + (1-Q.real A)) := by
  have h : ∃ A, MeasurableSet A ∧ P.real A ≠ Q.real A := by
    by_contra! he
    apply hne
    ext A ha
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P A) (measure_ne_top Q A)).mp (he A ha)
  obtain ⟨A,ha,hh⟩ := h
  obtain ⟨t,ht⟩ := log_mgf_gap hh
  exact ⟨A,t,ha,ht⟩

#print axioms log_mgf_gap
#print axioms eventTest
#print axioms event_integral
#print axioms event_exponential
#print axioms separating_event
end Paper2.Rare
end
