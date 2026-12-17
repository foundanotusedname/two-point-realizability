import Pilot.Paper1Tail.QuartetShortMembers

/-! Each retained long request has exactly the assigned signs at both
endpoints, with two additional negative sites for a quartet. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 2600000
variable {d K : ℕ} {i j : Fin d} {x u a v y : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

theorem assigned_ticket (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {t : Ticket d} (ht : ω ∈ chosen K A L (unitVec i) P t)
    (hx : x ∈ footprint t) (p : Bool × Bool) :
    ¬free (tiles i j) ω.1.1 (x+offset i j p) ∧
      allocation i j K A L P ω (x+offset i j p) = route i j x p (some t) := by
  have hh := chosen_reserved ht x hx
  refine ⟨allocation_pos i j hh p,?_⟩
  rw [allocation_at hij hh,atStart,(ticket_some hd hl (axis_norm i) hp t).mpr ⟨hx,ht⟩]

theorem long_first (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {t : Ticket d} (ht : ω ∈ chosen K A L (unitVec i) P t)
    (b : Bool) : ¬free (tiles i j) ω.1.1 (t.1+step j b+0) ∧
      allocation i j K A L P ω (t.1+step j b+0) = (t.1+step j b,charge (.inr t.2) 0) := by
  have h := assigned_ticket hd hij hl hp ht (first_mem t) (false,b)
  rcases t with ⟨a,v,_|y⟩ <;> simpa [offset,step,route,charge] using h

theorem long_second (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {t : Ticket d} (ht : ω ∈ chosen K A L (unitVec i) P t)
    (b : Bool) : ¬free (tiles i j) ω.1.1 (t.1+step j b+t.2.1) ∧
      allocation i j K A L P ω (t.1+step j b+t.2.1) = (t.1+step j b,charge (.inr t.2) t.2.1) := by
  have hn := neq_far (chosen_bounds hl (axis_norm i) hp ht).1.1
  have hm : t.1+t.2.1 ∈ footprint t := by
    rcases t with ⟨a,v,_|y⟩ <;> simp [footprint,duo,trio]
  have h := assigned_ticket hd hij hl hp ht hm (false,b)
  have he : t.1+step j b+t.2.1 = t.1+t.2.1 + offset i j (false,b) := by
    rw [offset,show step i (false,b).1 = 0 by rfl]; abel
  rw [he]
  refine ⟨h.1,h.2.trans ?_⟩
  rcases t with ⟨a,v,_|y⟩ <;> change v ≠ 0 at hn <;> simp [route,charge,hn]

theorem long_middle (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (ht : ω ∈ chosen K A L (unitVec i) P (a,v,some y))
    (b c : Bool) : ¬free (tiles i j) ω.1.1 (a+step j b+(y+step i c)) ∧
      allocation i j K A L P ω (a+step j b+(y+step i c)) =
        (a+step j b,charge (.inr (v,some y)) (y+step i c)) := by
  have ha := (chosen_bounds hl (axis_norm i) hp ht).1
  have hd' : apart ((0:Grid d),v,some y) := ha
  obtain ⟨_,hy,hv,hy',hv',_⟩ := quartet_distinct i hd'
  have hm : a+y ∈ footprint (a,v,some y) := by simp [footprint,trio]
  have h := assigned_ticket hd hij hl hp ht hm (c,b)
  have he : a+step j b+(y+step i c) = a+y+offset i j (c,b) := by simp only [offset]; abel
  rw [he]
  refine ⟨h.1,h.2.trans ?_⟩
  cases c <;> simp [route,charge,step,hy,hv,hy',hv']

theorem long_members (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {r : Grid d × Option (Grid d)}
    (hh : ω ∈ root i j K A L P (.inr r) x) (hu : u ∈ sites i j (.inr r)) :
    ¬free (tiles i j) ω.1.1 (x+u) ∧ allocation i j K A L P ω (x+u) = (x,charge (.inr r) u) := by
  obtain ⟨a,b,rfl,ht⟩ := at_row (j:=j) (E:=fun z => chosen K A L (unitVec i) P (z,r)) hh
  rcases r with ⟨v,_|y⟩
  · simp only [sites,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact long_first hd hij hl hp ht b
    · exact long_second hd hij hl hp ht b
  · simp only [sites,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact long_first hd hij hl hp ht b
    · exact long_second hd hij hl hp ht b
    · simpa only [step,Bool.false_eq_true,if_false,add_zero] using long_middle hd hij hl hp ht b false
    · exact long_middle hd hij hl hp ht b true

#print axioms assigned_ticket
#print axioms long_first
#print axioms long_second
#print axioms long_middle
#print axioms long_members
end Paper1Tail.Square
end
