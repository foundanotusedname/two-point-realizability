import Pilot.Paper1Tail.QuartetPattern
import Pilot.Paper1Tail.QuartetAllocation

/-! An occurring short pair determines both assigned signs and keys. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 2100000
variable {d K : ℕ} {i j : Fin d} {x u : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

theorem at_row {E : Grid d → Set (Fields d)} (h : ω ∈ rows j E x) :
    ∃ a b, x = a + step j b ∧ ω ∈ E a := by
  rcases h with h|h
  · exact ⟨x,false,by simp [step],h⟩
  · exact ⟨x-unitVec j,true,by simp [step],h⟩

theorem allocation_pos (i j : Fin d) (hx : ω.1.1 ∈ reserved x) (p : Bool × Bool) :
    ¬free (tiles i j) ω.1.1 (x+offset i j p) := by
  intro hf
  exact hf _ (tiles_mem.mpr ⟨p,rfl⟩) (by rw [add_sub_cancel_right]; exact hx)

theorem horizontal_members (hij : i ≠ j) (hh : ω ∈ root i j K A L P (.inl false) x)
    (hu : u ∈ sites i j (.inl false)) :
    ¬free (tiles i j) ω.1.1 (x+u) ∧ allocation i j K A L P ω (x+u) = (x,charge (.inl false) u) := by
  obtain ⟨a,b,rfl,ha⟩ := at_row (j:=j) (E:=idle K A L (unitVec i) P) hh
  have he : ∃ c, u = step i c := by
    simp only [sites,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨c,rfl⟩ := he
  have hr : a+step j b+step i c = a + offset i j (c,b) := by simp only [offset]; abel
  rw [hr,allocation_at hij ha.1,atStart,ticket_none.mpr ha.2,route]
  refine ⟨allocation_pos i j ha.1 _,?_⟩
  cases c <;> simp [charge,step,polarity,unit_ne]

theorem vertical_members (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hh : ω ∈ root i j K A L P (.inl true) x)
    (hu : u ∈ sites i j (.inl true)) :
    ¬free (tiles i j) ω.1.1 (x+u) ∧ allocation i j K A L P ω (x+u) = (x,charge (.inl true) u) := by
  obtain ⟨t,ht,he⟩ := hh
  have hm := endpoint_mem he
  unfold endpoint at he
  have hx := chosen_reserved ht _ hm
  have hb : ∃ b, u = step j b := by
    simp only [sites,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨b,rfl⟩ := hb
  have hr : x+step j b = (x-unitVec i) + offset i j (true,b) := by
    simp only [offset,step,if_true]; abel
  rw [hr,allocation_at hij hx,atStart,(ticket_some hd hl (axis_norm i) hp t).mpr ⟨hm,ht⟩,
    route,if_pos he,if_pos rfl,sub_add_cancel]
  refine ⟨allocation_pos i j hx _,?_⟩
  cases b <;> simp [charge,step,polarity,unit_ne]

#print axioms at_row
#print axioms allocation_pos
#print axioms horizontal_members
#print axioms vertical_members
end Paper1Tail.Square
end
