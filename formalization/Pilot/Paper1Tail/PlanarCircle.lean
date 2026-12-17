import Pilot.Paper1Tail.PlanarRotation
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! Rotation average of a bounded displacement test. Normalization is by
Haar probability on the unit circle, so it is unchanged by the direction
of any fixed nonzero vector. -/
open Paper1Tail.Kernel MeasureTheory MeasureTheory.Measure
noncomputable section
namespace Paper1Tail.Planar

abbrev toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

def spin (a : Circle) : Orth := (toPlane.symm.trans (rotation a)).trans toPlane

theorem spin_apply (a : Circle) (x : Plane) : spin a x = toPlane ((a:ℂ) * toPlane.symm x) := rfl

theorem spin_rotation (a : Circle) : Rotation (spin a) := by
  have ha : (a:ℂ).re ^ 2 + (a:ℂ).im ^ 2 = 1 := by
    have h := coord_norm (toPlane a)
    rw [toPlane.norm_map,Circle.norm_coe,one_pow] at h
    exact h.symm
  intro x y
  rw [spin_apply,spin_apply]
  simp [cross,toPlane,Complex.mul_re,Complex.mul_im]
  linear_combination (x 0 * y 1 - x 1 * y 0) * ha

theorem spin_continuous : Continuous (fun p : Circle × Plane => spin p.1 p.2) := by
  simp only [spin_apply]
  exact toPlane.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
    (toPlane.symm.continuous.comp continuous_snd))

scoped instance circleMeas : MeasurableSpace Circle := borel Circle
scoped instance circleBorel : BorelSpace Circle := ⟨rfl⟩

def directions : Measure Circle := haarMeasure ⊤
instance directions_haar : IsHaarMeasure directions := Measure.isHaarMeasure_haarMeasure ⊤
instance directions_prob : IsProbabilityMeasure directions := IsProbabilityMeasure.mk haarMeasure_self

def circular (f : Plane → ℝ) (r : ℝ) := ∫ a, f (toPlane ((a:ℂ) * r)) ∂directions

theorem circular_meas {f : Plane → ℝ} (hf : Measurable f) : Measurable (circular f) := by
  have h : Continuous (fun p : ℝ × Circle => toPlane ((p.2:ℂ) * p.1)) :=
    toPlane.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul
      (Complex.continuous_ofReal.comp continuous_fst))
  exact ((hf.comp h.measurable).stronglyMeasurable.integral_prod_right' (ν:=directions)).measurable

theorem circular_bound {f : Plane → ℝ} {M : ℝ} (hf : ∀ z, |f z| ≤ M) (r : ℝ) :
    |circular f r| ≤ M := by
  rw [circular,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=M) ?_).trans_eq (by rw [measureReal_univ_eq_one,mul_one])
  exact Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hf _

theorem circular_zero (f : Plane → ℝ) : circular f 0 = f 0 := by
  simp only [circular,Complex.ofReal_zero,mul_zero,map_zero,integral_const,measureReal_univ_eq_one,one_smul]

theorem circular_spin (f : Plane → ℝ) (x : Plane) :
    (∫ a, f (spin a x) ∂directions) = circular f ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx,circular_zero]
  have h : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  let b : Circle := ⟨toPlane.symm x / ‖x‖,by
    change toPlane.symm x / (‖x‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,toPlane.symm.norm_map,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hx)]⟩
  have he (a : Circle) : spin a x = toPlane (((b*a:Circle):ℂ) * ‖x‖) := by
    rw [spin_apply,Circle.coe_mul,mul_comm (b:ℂ),mul_assoc]
    exact congrArg (fun z => toPlane ((a:ℂ)*z)) (div_mul_cancel₀ _ h).symm
  simp_rw [he]
  exact integral_mul_left_eq_self (μ:=directions) (fun a : Circle => f (toPlane ((a:ℂ)*‖x‖))) b

#print axioms spin_apply
#print axioms spin_rotation
#print axioms spin_continuous
#print axioms directions_haar
#print axioms directions_prob
#print axioms circular_meas
#print axioms circular_bound
#print axioms circular_zero
#print axioms circular_spin
end Paper1Tail.Planar
end
