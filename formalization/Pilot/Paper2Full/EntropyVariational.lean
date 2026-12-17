import Pilot.Paper2Full.EntropyDual
import Pilot.Paper2Full.EntropyPacking

/-! Sharp normalized exponential tests, with no absolute continuity assumed. -/
open MeasureTheory InformationTheory Real Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 450000
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]

theorem normalize_test {f : X → ℝ} (hf : Measurable f) (hp : Integrable f P)
    (hq : Integrable (fun x => exp (f x)) Q) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g P ∧ Integrable (fun x => exp (g x)) Q ∧
      (∫ x, exp (g x) ∂Q) = 1 ∧
      (∫ x, f x ∂P) - ((∫ x, exp (f x) ∂Q) - 1) ≤ ∫ x, g x ∂P := by
  let m := ∫ x, exp (f x) ∂Q
  have hm : 0 < m := by
    have hn : ∀ᵐ x ∂Q, 0 ≤ exp (f x) := ae_of_all _ fun x => (exp_pos _).le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hn hq).mp hz.symm
    obtain ⟨x,hx⟩ := he.exists
    exact (exp_pos (f x)).ne' hx
  have he : (fun x => exp (f x - log m)) = (fun x => exp (f x)/m) :=
    funext fun x => by rw [exp_sub,exp_log hm]
  refine ⟨fun x => f x-log m,hf.sub measurable_const,hp.sub (integrable_const _),?_,?_,?_⟩
  · rw [he]
    exact hq.div_const _
  · rw [he,integral_div]
    exact div_self hm.ne'
  · rw [integral_sub hp (integrable_const _),integral_const,show P.real univ = 1 by simp,one_smul]
    exact sub_le_sub_left (log_le_sub_one_of_pos hm) _

theorem entropy_variational {r : ℝ} (h : ENNReal.ofReal r < klDiv P Q) :
    ∃ f : X → ℝ, Measurable f ∧ Integrable f P ∧ Integrable (fun x => exp (f x)) Q ∧
      (∫ x, exp (f x) ∂Q) = 1 ∧ r < ∫ x, f x ∂P := by
  classical
  by_cases ha : P ≪ Q
  · by_contra hn
    apply not_le_of_gt h
    apply entropy_dual_ac ha
    intro f hf hp hq
    obtain ⟨g,hg,hp',hq',he,hl⟩ := normalize_test hf hp hq
    exact ENNReal.ofReal_le_ofReal (hl.trans (le_of_not_gt
      (fun he' => hn ⟨g,hg,hp',hq',he,he'⟩)))
  have hx : ∃ A : Set X, MeasurableSet A ∧ Q A = 0 ∧ P A ≠ 0 := by
    by_contra hn
    apply ha
    intro A hz
    have he : P (toMeasurable Q A) = 0 := by
      by_contra hp
      exact hn ⟨_,measurableSet_toMeasurable Q A,(measure_toMeasurable A).trans hz,hp⟩
    exact measure_mono_null (subset_toMeasurable Q A) he
  obtain ⟨A,hm,hq,hp⟩ := hx
  have hp' : 0 < P.real A := ENNReal.toReal_pos hp (measure_ne_top P A)
  let t := (r+1)/P.real A
  obtain ⟨hi,he⟩ := event_integral P hm (Q.real A) t
  obtain ⟨hj,hk⟩ := event_exponential Q hm t
  refine ⟨_,event_measurable hm _ _,hi,hj,hk,?_⟩
  rw [he,show Q.real A = 0 by simp [measureReal_def,hq],zero_mul,sub_zero,zero_add,log_one,
    sub_zero]
  unfold t
  rw [mul_div_cancel₀ _ hp'.ne']
  linarith

#print axioms normalize_test
#print axioms entropy_variational
end Paper2.Rare
end
