import Mathlib

/-!
# A nonnegative compactly supported first moment test of integral one
-/

open Set MeasureTheory
noncomputable section
namespace Paper2.Period

theorem exists_unit_test (d : Type) [Fintype d] :
    ∃ φ : (d → ℝ) → ℝ, Continuous φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ (∫ x, φ x ∂volume) = 1 := by
  obtain ⟨F,hF,_,hs,hp⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (0 : d → ℝ))) isClosed_empty (disjoint_empty _)
  have h0 : F 0 = 1 := hF (mem_singleton _)
  have hpos : 0 < ∫ x, F x ∂volume := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).1)
      (F.continuous.integrable_of_hasCompactSupport hs)).mpr
    exact F.continuous.isOpen_support.measure_pos volume ⟨0,show F 0 ≠ 0 from ne_of_eq_of_ne h0 one_ne_zero⟩
  let c := (∫ x, F x ∂volume)⁻¹
  refine ⟨fun x => c * F x,continuous_const.mul F.continuous,?_,
    fun x => mul_nonneg (inv_nonneg.mpr hpos.le) (hp x).1,?_⟩
  · apply (show IsCompact (tsupport (⇑F)) from hs).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    intro h
    exact hx (by simp [h])
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

#print axioms exists_unit_test

end Paper2.Period
