import Pilot.Paper1Tail.QuartetRoot
import Pilot.Paper1Tail.QuartetLocator

/-! At a representative, the tile index and the incident ticket distinguish
all four group types. In particular two different types cannot have a common root. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1600000
variable {d K : ℕ} {i j : Fin d} {x : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

def decode (p : Bool × Bool) (t : Option (Ticket d)) : Kind d :=
  if p.1 then .inl true else match t with
  | none => .inl false
  | some u => .inr u.2

theorem row_cases {E : Grid d → Set (Fields d)} (h : ω ∈ rows j E x) :
    ∃ b : Bool, ω ∈ E (x - offset i j (false,b)) := by
  rcases h with h|h
  · exact ⟨false,by simpa [offset,step] using h⟩
  · exact ⟨true,by simpa [offset,step] using h⟩

theorem decode_root (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {g : Kind d} (hg : ω ∈ root i j K A L P g x) :
    ∃ p, locate i j ω.1.1 x = some p ∧
      decode p (ticketAt K A L (unitVec i) P ω (x - offset i j p)) = g := by
  rcases g with (_|_)|v
  · obtain ⟨b,hb⟩ := row_cases (i:=i) (j:=j) (E:=idle K A L (unitVec i) P) hg
    refine ⟨(false,b),(locate_some hij _).mpr hb.1,?_⟩
    rw [ticket_none.mpr hb.2]
    rfl
  · obtain ⟨t,ht,he⟩ := hg
    refine ⟨(true,false),(locate_some hij _).mpr ?_,rfl⟩
    simpa [offset,step] using chosen_reserved ht _ (endpoint_mem he)
  · obtain ⟨b,hb⟩ := row_cases (i:=i) (j:=j) (E:=fun a => chosen K A L (unitVec i) P (a,v)) hg
    let a := x - offset i j (false,b)
    have hx := first_mem (a,v)
    refine ⟨(false,b),(locate_some hij _).mpr (chosen_reserved hb _ hx),?_⟩
    rw [(ticket_some hd hl (axis_norm i) hp (a,v)).mpr ⟨hx,hb⟩]
    rfl

theorem root_unique (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {g f : Kind d} (hg : ω ∈ root i j K A L P g x)
    (hf : ω ∈ root i j K A L P f x) : g = f := by
  obtain ⟨p,hp',hg'⟩ := decode_root hd hij hl hp hg
  obtain ⟨q,hq,hf'⟩ := decode_root hd hij hl hp hf
  have he := Option.some.inj (hp'.symm.trans hq)
  subst q
  exact hg'.symm.trans hf'

theorem root_covered (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) {g : Kind d} (hg : ω ∈ root i j K A L P g x) :
    ¬free (tiles i j) ω.1.1 x := by
  obtain ⟨p,hp',_⟩ := decode_root hd hij hl hp hg
  rw [← locate_none,hp']
  simp

#print axioms row_cases
#print axioms decode_root
#print axioms root_unique
#print axioms root_covered
end Paper1Tail.Square
end
