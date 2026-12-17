import Pilot.Paper1Tail.QuartetLocator
import Pilot.Paper1Tail.QuartetTicketAt

/-! A group representative and a sign for every reserved vertex.
The endpoints use their left column, while a middle tile contributes both columns. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1200000
variable {d : ℕ} {i j : Fin d} {x : Grid d}

def polarity (a : Bool) : ℝ := if a then -1 else 1

def route (i j : Fin d) (x : Grid d) (p : Bool × Bool) : Option (Ticket d) → Grid d × ℝ
  | none => (x + step j p.2,polarity p.1)
  | some t =>
    if x = t.1 ∨ x = t.1+t.2.1 then
      if p.1 then (x + unitVec i,polarity p.2)
      else (t.1 + step j p.2,if x = t.1 then 1 else if t.2.2 = none then -1 else 1)
    else (t.1 + step j p.2,-1)

theorem route_sign (i j : Fin d) (x : Grid d) (p : Bool × Bool) (u : Option (Ticket d)) :
    (route i j x p u).2 = 1 ∨ (route i j x p u).2 = -1 := by
  cases u <;> simp only [route] <;> unfold polarity <;> split_ifs <;> simp

theorem route_move (i j : Fin d) (x b : Grid d) (p : Bool × Bool) (u : Option (Ticket d)) :
    route i j (b+x) p (u.map (slide b)) = Prod.map (b+·) id (route i j x p u) := by
  cases u with
  | none => simp [route,add_assoc]
  | some t =>
    change route i j (b+x) p (some (slide b t)) = _
    simp only [route,slide,add_assoc,add_right_inj]
    split_ifs <;> simp [add_assoc]

def atStart (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (ω : Fields d)
    (x : Grid d) (p : Bool × Bool) := route i j x p (ticketAt K A L (unitVec i) P ω x)

theorem atStart_meas (hd : 0 < d) (i j : Fin d) (K : ℕ) (A : ℝ) {L : ℝ} (hl : 200000 ≤ L)
    {P : Grid d → ℝ} (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (x : Grid d) (p : Bool × Bool) :
    Measurable (fun ω => atStart i j K A L P ω x p) :=
  (measurable_of_countable (route i j x p)).comp (ticket_meas hd hl (axis_norm i) hp K A x)

theorem atStart_shift (hd : 0 < d) (i j : Fin d) (K : ℕ) (A : ℝ) {L : ℝ} (hl : 200000 ≤ L)
    {P : Grid d → ℝ} (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (ω : Fields d)
    (x b : Grid d) (p : Bool × Bool) :
    atStart i j K A L P ω (b+x) p = Prod.map (b+·) id (atStart i j K A L P (move b ω) x p) := by
  rw [atStart,ticket_shift hd hl (axis_norm i) hp,route_move]
  rfl

#print axioms route_sign
#print axioms route_move
#print axioms atStart_meas
#print axioms atStart_shift
end Paper1Tail.Square
end
