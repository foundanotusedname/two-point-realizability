import Pilot.Paper1Tail.QuartetRootUnique
import Pilot.Paper1Tail.QuartetAllocation

/-! Existence of the rooted group of each reserved site. A middle tile has
no additional vertical pair. Its two columns belong to the same row group. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1800000
variable {d K : ℕ} {i j : Fin d} {x : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

theorem row_of_event {E : Grid d → Set (Fields d)} (h : ω ∈ E x) (j : Fin d) (b : Bool) :
    ω ∈ rows j E (x+step j b) := by
  cases b
  · exact Or.inl (by simpa [step] using h)
  · exact Or.inr (by simpa [step] using h)

theorem root_at_start (hd : 0 < d) (i j : Fin d) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hx : ω.1.1 ∈ reserved x) (p : Bool × Bool) :
    ∃ g, ω ∈ root i j K A L P g (atStart i j K A L P ω x p).1 := by
  unfold atStart
  cases hh : ticketAt K A L (unitVec i) P ω x with
  | none =>
    have h : ω ∈ idle K A L (unitVec i) P x := ⟨hx,ticket_none.mp hh⟩
    exact ⟨.inl false,row_of_event h j p.2⟩
  | some t =>
    obtain ⟨_,ht⟩ := (ticket_some hd hl (axis_norm i) hp t).mp hh
    have ha : ω ∈ requestRows j K A L (unitVec i) P t.2 (t.1+step j p.2) :=
      row_of_event (E:=fun y => chosen K A L (unitVec i) P (y,t.2)) (x:=t.1) ht j p.2
    by_cases he : x = t.1 ∨ x = t.1+t.2.1
    · by_cases hb : p.1 = true
      · have hv : ω ∈ upright i K A L P (x+unitVec i) := ⟨t,ht,by simpa using he⟩
        rw [route,if_pos he,if_pos hb]
        exact ⟨.inl true,hv⟩
      · rw [route,if_pos he,if_neg hb]
        exact ⟨.inr t.2,ha⟩
    · rw [route,if_neg he]
      exact ⟨.inr t.2,ha⟩

theorem root_exists (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hx : ¬free (tiles i j) ω.1.1 x) :
    ∃ g, ω ∈ root i j K A L P g (allocation i j K A L P ω x).1 := by
  rw [← locate_none] at hx
  unfold allocation
  cases hh : locate i j ω.1.1 x with
  | none => exact (hx hh).elim
  | some p => exact root_at_start hd i j hl hp ((locate_some hij p).mp hh) p

theorem allocation_covered (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (K : ℕ) (A : ℝ) (ω : Fields d) (x : Grid d) :
    free (tiles i j) ω.1.1 (allocation i j K A L P ω x).1 ↔ free (tiles i j) ω.1.1 x := by
  by_cases hf : free (tiles i j) ω.1.1 x
  · rw [allocation,(locate_none i j _ _).mpr hf]
    exact Iff.rfl
  · obtain ⟨g,hg⟩ := root_exists (K:=K) (A:=A) hd hij hl hp hf
    exact iff_of_false (root_covered hd hij hl hp hg) hf

#print axioms row_of_event
#print axioms root_at_start
#print axioms root_exists
#print axioms allocation_covered
end Paper1Tail.Square
end
