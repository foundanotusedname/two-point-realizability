import Pilot.Paper1Tail.QuartetSwitchEdges
import Pilot.Paper1Tail.QuartetSquare
import Pilot.Paper1Tail.QuartetSpinDifference

/-! Recover the base profile from the calibrated mesh and the two additional
short edges. Every coordinate axis already has a positive matching rate. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open Paper1Tail.QuartetSpin (atom both)
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ}
set_option maxHeartbeats 1700000

theorem both_even (v z : Grid d) : both v (-z) = both v z := by
  have he : v = -z ↔ -v = z := ⟨fun h => by rw [h,neg_neg],fun h => by rw [← h,neg_neg]⟩
  simp only [both,atom,neg_inj,he]
  ring

theorem both_nonneg (v z : Grid d) : 0 ≤ both v z := by
  unfold both atom
  split <;> split <;> norm_num

theorem coefficient_profile (D : Finset (Grid d)) (i j : Fin d) (C c : Grid d → ℝ)
    {L α β : ℝ} (hL : 1 < L) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf : (Function.support c).Finite) (hc : ∀ z, 0 ≤ c z)
    (hs : ∀ z, ‖z‖ < L → baseRate D z ≤ c z)
    (hshape : ∀ z, z ≠ 0 → C z = (-(c z + c (-z)) - α * both (unitVec i) z -
      β * both (unitVec j) z) / 4) :
    (∀ z, C (-z) = C z) ∧ (Function.support C).Finite ∧
      (∀ z, z ≠ 0 → C z ≤ 0) ∧ (∀ a, C (unitVec a) < 0) := by
  have hle (z) (hn : z ≠ 0) : C z ≤ -(c z + c (-z)) / 4 := by
    rw [hshape z hn]
    linarith [mul_nonneg hα (both_nonneg (unitVec i) z),mul_nonneg hβ (both_nonneg (unitVec j) z)]
  refine ⟨?_,?_,?_,?_⟩
  · intro z
    by_cases h : z = 0
    · rw [h,neg_zero]
    rw [hshape _ (neg_ne_zero.mpr h),hshape _ h,neg_neg,both_even,both_even,add_comm (c (-z))]
  · let S : Finset (Grid d) := {0,unitVec i,-unitVec i,unitVec j,-unitVec j}
    apply ((S.finite_toSet.union hf).union (hf.image Neg.neg)).subset
    intro z hz
    by_contra hh
    have hm : z ∉ S := fun h => hh (Or.inl (Or.inl h))
    have h₁ : c z = 0 := Classical.byContradiction fun h => hh (Or.inl (Or.inr h))
    have h₂ : c (-z) = 0 := Classical.byContradiction fun h => hh (Or.inr ⟨-z,h,neg_neg z⟩)
    simp only [S,mem_insert,mem_singleton,not_or] at hm
    obtain ⟨h₀,ha,hb,hd,he⟩ := hm
    apply hz
    rw [hshape _ h₀,h₁,h₂]
    simp [both,atom,Ne.symm ha,Ne.symm hb,Ne.symm hd,Ne.symm he]
  · intro z hz
    linarith [hle z hz,hc z,hc (-z)]
  · intro a
    have hp := (unit_rates D a).1.trans_le (hs _ ((Square.axis_norm a).trans_lt hL))
    linarith [hle _ (unit_ne a),hc (-unitVec a)]

#print axioms both_even
#print axioms both_nonneg
#print axioms coefficient_profile
end Paper1Tail.QuartetSwitch
end
