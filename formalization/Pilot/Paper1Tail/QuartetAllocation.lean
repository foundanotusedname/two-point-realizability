import Pilot.Paper1Tail.PivotalRead
import Pilot.Paper1Tail.QuartetRoute

/-! A measurable covariant assignment of representatives and signs on the
reserved part of the lattice. Uncovered vertices temporarily name themselves. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1800000
variable {d K : ℕ} {i j : Fin d} {x : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

def byCell (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (ω : Fields d)
    (x : Grid d) : Option (Bool × Bool) → Grid d × ℝ
  | none => (x,1)
  | some p => atStart i j K A L P ω (x-offset i j p) p

def allocation (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (ω : Fields d) (x : Grid d) :=
  byCell i j K A L P ω x (locate i j ω.1.1 x)

theorem allocation_at (hij : i ≠ j) (hx : ω.1.1 ∈ reserved x) (p : Bool × Bool) :
    allocation i j K A L P ω (x+offset i j p) = atStart i j K A L P ω x p := by
  have h : locate i j ω.1.1 (x+offset i j p) = some p :=
    (locate_some hij p).mpr (by simpa using hx)
  rw [allocation,h,byCell,add_sub_cancel_right]

theorem allocation_sign (i j : Fin d) (K : ℕ) (A L : ℝ) (P : Grid d → ℝ) (ω : Fields d) (x : Grid d) :
    (allocation i j K A L P ω x).2 = 1 ∨ (allocation i j K A L P ω x).2 = -1 := by
  unfold allocation
  cases locate i j ω.1.1 x with
  | none => exact Or.inl rfl
  | some p => exact route_sign _ _ _ _ _

theorem allocation_meas (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (K : ℕ) (A : ℝ) (x : Grid d) :
    Measurable (fun ω => allocation i j K A L P ω x) := by
  have hloc : Measurable (fun ω : Fields d => locate i j ω.1.1 x) :=
    (locate_meas hij x).comp (measurable_fst.comp measurable_fst)
  apply Paper1Tail.Pivotal.lookup_measurable (f:=fun ω => byCell i j K A L P ω x) _ hloc
  intro p
  cases p with
  | none => exact measurable_const
  | some p => exact atStart_meas hd i j K A hl hp _ _

theorem allocation_shift (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (K : ℕ) (A : ℝ) (ω : Fields d) (b x : Grid d) :
    allocation i j K A L P ω (b+x) = Prod.map (b+·) id (allocation i j K A L P (move b ω) x) := by
  unfold allocation
  rw [locate_shift hij]
  change byCell i j K A L P ω (b+x) (locate i j (move b ω).1.1 x) = _
  cases locate i j (move b ω).1.1 x with
  | none => rfl
  | some p =>
    rw [byCell,byCell,add_sub_assoc]
    exact atStart_shift hd i j K A hl hp ω _ _ _

#print axioms allocation_at
#print axioms allocation_sign
#print axioms allocation_meas
#print axioms allocation_shift
end Paper1Tail.Square
end
