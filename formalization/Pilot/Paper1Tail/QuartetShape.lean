import Pilot.Paper1Tail.QuartetSeparation

/-! Absolute locations of the ordered pair and triple, with distinct
roles for the two types. Nonzero displacement is derived from separation. -/
open Finset Paper1Full.Resampling Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.Request
variable {d : ℕ} {x h y : Grid d}

def duo (x h : Grid d) : Finset (Grid d) := {x,x+h}
def trio (x h y : Grid d) : Finset (Grid d) := {x,x+h,x+y}
def pairRole (x z : Grid d) : Fin 5 := if z = x then 3 else 4
def tripleRole (x h z : Grid d) : Fin 5 := if z = x then 0 else if z = x+h then 1 else 2

theorem duo_mem {z : Grid d} : z ∈ duo x h ↔ z = x ∨ z = x+h := by simp [duo]
theorem trio_mem {z : Grid d} : z ∈ trio x h y ↔ z = x ∨ z = x+h ∨ z = x+y := by simp [trio]

theorem neq_far (hh : 6 < ‖h‖) : h ≠ 0 := by
  rintro rfl
  norm_num at hh

theorem duo_card (x : Grid d) (hh : 6 < ‖h‖) : (duo x h).card = 2 := by
  have he : x ≠ x+h := by simpa using (neq_far hh)
  simp [duo,he]

theorem trio_card (x : Grid d) (hh : 6 < ‖h‖) (hy : 6 < ‖y‖) (hd : 6 < ‖h-y‖) :
    (trio x h y).card = 3 := by
  have he : x ≠ x+h := by simpa using (neq_far hh)
  have hf : x ≠ x+y := by simpa using (neq_far hy)
  have hg : x+h ≠ x+y := by simpa using (sub_ne_zero.mp (neq_far hd))
  simp [trio,he,hf,hg,sub_ne_zero.mp (neq_far hd)]

theorem duo_sep (x : Grid d) (hh : 6 < ‖h‖) :
    ∀ a ∈ duo x h, ∀ b ∈ duo x h, b ≠ a → 6 < ‖b-a‖ := by
  intro a ha b hb hn
  rcases duo_mem.mp ha with rfl|rfl <;> rcases duo_mem.mp hb with rfl|rfl <;> simp_all

theorem trio_sep (x : Grid d) (hh : 6 < ‖h‖) (hy : 6 < ‖y‖) (hd : 6 < ‖h-y‖) :
    ∀ a ∈ trio x h y, ∀ b ∈ trio x h y, b ≠ a → 6 < ‖b-a‖ := by
  intro a ha b hb hn
  have hr : 6 < ‖y-h‖ := by rwa [norm_sub_rev]
  rcases trio_mem.mp ha with rfl|rfl|rfl <;> rcases trio_mem.mp hb with rfl|rfl|rfl <;>
    simp_all [add_sub_add_left_eq_sub]

#print axioms duo_mem
#print axioms trio_mem
#print axioms neq_far
#print axioms duo_card
#print axioms trio_card
#print axioms duo_sep
#print axioms trio_sep
end Paper1Tail.Request
end
