import Pilot.Paper1Tail.QuartetShape

/-! Recovering an ordered request from its footprint and its role map. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Request
variable {d : ℕ} {x h y x' h' y' : Grid d}

theorem duo_identify (hh : 6 < ‖h‖) (hs : duo x h = duo x' h')
    (hr : ∀ a ∈ duo x h, pairRole x a = pairRole x' a) : x = x' ∧ h = h' := by
  have h0 := hr x (duo_mem.mpr (Or.inl rfl))
  have he : x = x' := by
    by_contra hn
    simp [pairRole,hn] at h0
  subst x'
  have hu : x+h ∈ duo x h' := hs ▸ (duo_mem.mpr (Or.inr rfl) : x+h ∈ duo x h)
  rcases duo_mem.mp hu with ha|ha
  · exact False.elim (neq_far hh (add_left_cancel (ha.trans (add_zero _).symm)))
  · exact ⟨rfl,add_left_cancel ha⟩

theorem trio_identify (hh : 6 < ‖h‖) (hy : 6 < ‖y‖) (hd : 6 < ‖h-y‖)
    (hs : trio x h y = trio x' h' y') (hr : ∀ a ∈ trio x h y, tripleRole x h a = tripleRole x' h' a) :
    x = x' ∧ h = h' ∧ y = y' := by
  classical
  have h0 := hr x (trio_mem.mpr (Or.inl rfl))
  have he : x = x' := by
    by_contra hn
    rw [tripleRole,if_pos rfl,tripleRole,if_neg hn] at h0
    split at h0 <;> contradiction
  subst x'
  have h1 := hr (x+h) (trio_mem.mpr (Or.inr (Or.inl rfl)))
  have he' : h = h' := by
    by_cases hn : h = h'
    · exact hn
    · simp [tripleRole,neq_far hh,hn] at h1
  subst h'
  have hu : x+y ∈ trio x h y' := hs ▸ (trio_mem.mpr (Or.inr (Or.inr rfl)) : x+y ∈ trio x h y)
  rcases trio_mem.mp hu with ha|ha|ha
  · exact False.elim (neq_far hy (add_left_cancel (ha.trans (add_zero _).symm)))
  · exact False.elim (sub_ne_zero.mp (neq_far hd) (add_left_cancel ha.symm))
  · exact ⟨rfl,rfl,add_left_cancel ha⟩

theorem different_kinds (hh : 6 < ‖h‖) (hh' : 6 < ‖h'‖) (hy' : 6 < ‖y'‖) (hd' : 6 < ‖h'-y'‖) :
    duo x h ≠ trio x' h' y' := by
  intro he
  have hh'' := congrArg Finset.card he
  rw [duo_card x hh,trio_card x' hh' hy' hd'] at hh''
  contradiction

#print axioms duo_identify
#print axioms trio_identify
#print axioms different_kinds
end Paper1Tail.Request
end
