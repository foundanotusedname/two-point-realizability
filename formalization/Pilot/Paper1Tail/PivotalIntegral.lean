import Pilot.Paper1Tail.PivotalMeasurable
import Pilot.Paper1Phase.FluxReal
import Mathlib.MeasureTheory.Integral.Pi

/-! One uniform mark realizes the two probabilities in the pivotal update.
The distribution of the mark is Lebesgue measure restricted to [0,1). -/
open MeasureTheory Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob

theorem threshold {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a b : ℝ) :
    (∫ t, if t < p then a else b ∂uniform) = p*a+(1-p)*b := by
  have hh : uniform.real (Set.Iio p) = p := by
    have he : Set.Iio p ∩ Set.Ico 0 1 = Set.Ico 0 p := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,lt_of_lt_of_le h.2 hp'⟩⟩
    rw [uniform,measureReal_restrict_apply measurableSet_Iio,he,Real.volume_real_Ico_of_le hp,sub_zero]
  have he : (fun t => if t < p then a else b) =
      fun t => (Set.Iio p).indicator (fun _ => a-b) t + b := by
    funext t
    by_cases h : t < p <;> simp [Set.indicator,h]
  rw [he,integral_add ((integrable_const _).indicator measurableSet_Iio) (integrable_const _),
    integral_indicator_const _ measurableSet_Iio,hh,integral_const,measureReal_univ_eq_one,one_smul,smul_eq_mul]
  ring

variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ}

theorem step_average {i j : I} (h : select (fractional x) = some (i,j)) (F : (I → ℝ) → ℝ) :
    (∫ t, F (step x t) ∂uniform) = average (x i) (x j) (fun u => F (update x i j u)) := by
  obtain ⟨hi,hj,_⟩ := select_some h
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := (Finset.mem_filter.mp hj).2
  obtain ⟨_,_,ha,hb⟩ := branches h1.1 h1.2 h2.1 h2.2
  simp only [step,h,marked,apply_ite F,average]
  exact threshold ha.le hb.le _ _

theorem step_mean (x : I → ℝ) (k : I) : (∫ t, step x t k ∂uniform) = x k := by
  cases hp : select (fractional x) with
  | none => simp [step,hp,marked]
  | some p =>
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj,_⟩ := select_some hp
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    exact (step_average hp (fun y => y k)).trans
      (pair_moments h1.1 h1.2 h2.1 h2.2 (x k) 0 (direction i j k) 0).1

theorem step_product (x : I → ℝ) {k l : I} (hkl : k ≠ l) :
    (∫ t, step x t k * step x t l ∂uniform) ≤ x k * x l := by
  cases hp : select (fractional x) with
  | none => simp [step,hp,marked]
  | some p =>
    rcases p with ⟨i,j⟩
    obtain ⟨hi,hj,_⟩ := select_some hp
    exact (step_average hp (fun y => y k * y l)).trans_le (update_moments hi hj k l hkl).2

#print axioms threshold
#print axioms step_average
#print axioms step_mean
#print axioms step_product
end Paper1Tail.Pivotal
end
