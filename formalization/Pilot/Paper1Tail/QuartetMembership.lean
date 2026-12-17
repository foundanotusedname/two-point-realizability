import Pilot.Paper1Tail.QuartetPattern
import Pilot.Paper1Tail.QuartetOccurs

/-! Membership in a rooted group, derived directly from a vertex's local
routing choice. Both middle vertices receive the negative sign. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 2600000
variable {d K : ℕ} {i j : Fin d} {x : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

theorem active_sites (i j : Fin d) (t : Ticket d) (x : Grid d) (p : Bool × Bool)
    (hx : x ∈ footprint t) (he : endpoint t x → p.1 ≠ true) :
    x + offset i j p - (t.1 + step j p.2) ∈ sites i j (.inr t.2) := by
  have heq : x + offset i j p - (t.1 + step j p.2) = (x-t.1)+step i p.1 := by unfold offset; abel
  rw [heq]
  rcases t with ⟨a,h,_|y⟩
  · rcases duo_mem.mp hx with rfl|rfl
    · have hp := he (Or.inl rfl)
      simp [sites,step,hp]
    · have hp := he (Or.inr rfl)
      simp [sites,step,hp]
  · rcases trio_mem.mp hx with rfl|rfl|rfl
    · have hp := he (Or.inl rfl)
      simp [sites,step,hp]
    · have hp := he (Or.inr rfl)
      simp [sites,step,hp]
    · by_cases hp : p.1 = true <;> simp [sites,step,hp]

theorem start_membership (hd : 0 < d) (i j : Fin d) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hx : ω.1.1 ∈ reserved x) (p : Bool × Bool) :
    ∃ g, ω ∈ root i j K A L P g (atStart i j K A L P ω x p).1 ∧
      x + offset i j p - (atStart i j K A L P ω x p).1 ∈ sites i j g := by
  unfold atStart
  cases hh : ticketAt K A L (unitVec i) P ω x with
  | none =>
    have h : ω ∈ idle K A L (unitVec i) P x := ⟨hx,ticket_none.mp hh⟩
    refine ⟨.inl false,row_of_event h j p.2,?_⟩
    have heq : x + offset i j p - (x + step j p.2) = step i p.1 := by unfold offset; abel
    simp only [route,heq]
    by_cases hb : p.1 = true <;> simp [sites,step,hb]
  | some t =>
    obtain ⟨hm,ht⟩ := (ticket_some hd hl (axis_norm i) hp t).mp hh
    have ha : ω ∈ requestRows j K A L (unitVec i) P t.2 (t.1+step j p.2) :=
      row_of_event (E:=fun y => chosen K A L (unitVec i) P (y,t.2)) (x:=t.1) ht j p.2
    by_cases he : x = t.1 ∨ x = t.1+t.2.1
    · by_cases hb : p.1 = true
      · have hv : ω ∈ upright i K A L P (x+unitVec i) := ⟨t,ht,by simpa using he⟩
        rw [route,if_pos he,if_pos hb]
        refine ⟨.inl true,hv,?_⟩
        have heq : x + offset i j p - (x + unitVec i) = step j p.2 := by
          rw [offset,show step i p.1 = unitVec i by simp [step,hb]]; abel
        simp only [heq]
        by_cases hv' : p.2 = true <;> simp [sites,step,hv']
      · rw [route,if_pos he,if_neg hb]
        exact ⟨.inr t.2,ha,active_sites i j t x p hm (fun _ => hb)⟩
    · rw [route,if_neg he]
      exact ⟨.inr t.2,ha,active_sites i j t x p hm (fun h => (he h).elim)⟩

theorem group_membership (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hx : ¬free (tiles i j) ω.1.1 x) :
    ∃ g, ω ∈ root i j K A L P g (allocation i j K A L P ω x).1 ∧
      x - (allocation i j K A L P ω x).1 ∈ sites i j g := by
  rw [← locate_none] at hx
  cases hh : locate i j ω.1.1 x with
  | none => exact (hx hh).elim
  | some p =>
    have h := start_membership (K:=K) (A:=A) hd i j hl hp ((locate_some hij p).mp hh) p
    rw [sub_add_cancel] at h
    rw [allocation,hh,byCell]
    exact h

#print axioms active_sites
#print axioms start_membership
#print axioms group_membership
end Paper1Tail.Square
end
