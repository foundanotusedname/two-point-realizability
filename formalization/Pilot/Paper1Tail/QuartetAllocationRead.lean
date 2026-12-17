import Pilot.Paper1Tail.QuartetAllocation
import Pilot.Paper1Tail.QuartetDetermination

/-! The allocation and its representative are determined in a finite window
on every input. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1600000
variable {d K : ℕ} {i j : Fin d} {x : Grid d} {ω ω' : Fields d} {A L : ℝ} {P : Grid d → ℝ}

def origins (i j : Fin d) (x : Grid d) (p : Bool × Bool) := x-offset i j p

theorem origins_bound (hij : i ≠ j) (x : Grid d) (p : Bool × Bool) : ‖origins i j x p - x‖ ≤ 1 := by
  have h := box_length (tiles_box hij (tiles_mem.mpr ⟨p,rfl⟩))
  rw [origins,show x - offset i j p - x = -offset i j p by abel,norm_neg]
  simpa using h

theorem allocation_fixed (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (hw : agrees x (scan hd K (origins i j x) ω) ω ω') :
    scan hd K (origins i j x) ω = scan hd K (origins i j x) ω' ∧
    locate i j ω.1.1 x = locate i j ω'.1.1 x ∧
    allocation i j K A L P ω x = allocation i j K A L P ω' x := by
  have hh := within_scan hd (origins_bound hij x) hw
  have hm : locate i j ω.1.1 x = locate i j ω'.1.1 x :=
    locate_ext hij (fun p => (reach_fixed hd (hh p)).2)
  refine ⟨scan_fixed hd (origins_bound hij x) hw,hm,?_⟩
  rw [allocation,allocation,hm]
  cases locate i j ω'.1.1 x with
  | none => rfl
  | some p =>
    have ht := ticket_fixed (A:=A) hd hl (axis_norm i) hp (hh p)
    unfold origins at ht
    rw [byCell,byCell,atStart,atStart,ht]

theorem step_bound (j : Fin d) (b : Bool) : ‖step j b‖ ≤ 1 := by
  cases b
  · simp [step]
  · exact axis_norm j

theorem atStart_bound (hd : 0 < d) (i j : Fin d) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (K : ℕ) (A : ℝ) (ω : Fields d) (x : Grid d) (p : Bool × Bool) :
    ‖(atStart i j K A L P ω x p).1 - x‖ ≤ (reach hd K (ω.1.2 x):ℝ) := by
  have h1 : 1 ≤ (reach hd K (ω.1.2 x):ℝ) := by
    exact_mod_cast (show 1 ≤ reach hd K (ω.1.2 x) by unfold reach; omega)
  unfold atStart
  cases ht : ticketAt K A L (unitVec i) P ω x with
  | none => simpa only [route,add_sub_cancel_left] using (step_bound j p.2).trans h1
  | some t =>
    obtain ⟨hx,ht'⟩ := (ticket_some hd hl (axis_norm i) hp t).mp ht
    have hc := chosen_scale hd (by linarith : 0 < L) hx ht'
    have hb := (chosen_bounds hl (axis_norm i) hp ht').2 x hx
    have hfar : ‖t.1 + step j p.2 - x‖ ≤ (reach hd K (ω.1.2 x):ℝ) := by
      have h := norm_sub_le_norm_sub_add_norm_sub (t.1 + step j p.2) t.1 x
      rw [add_sub_cancel_left,norm_sub_rev t.1 x] at h
      linarith [step_bound j p.2,norm_nonneg (x-t.1)]
    have hnear : ‖x + unitVec i - x‖ ≤ (reach hd K (ω.1.2 x):ℝ) := by
      rw [add_sub_cancel_left]; exact (axis_norm i).trans h1
    simp only [route]
    split_ifs <;> first | exact hnear | exact hfar

theorem allocation_bound (hd : 0 < d) (hij : i ≠ j) (hl : 200000 ≤ L)
    (hp : ∀ h, P h ≠ 0 → L ≤ ‖h‖) (K : ℕ) (A : ℝ) (ω : Fields d) (x : Grid d) :
    ‖(allocation i j K A L P ω x).1 - x‖ ≤ (scan hd K (origins i j x) ω : ℝ) := by
  unfold allocation
  cases locate i j ω.1.1 x with
  | none => simp [byCell]
  | some p =>
    let v := origins i j x p
    have h : (reach hd K (ω.1.2 v):ℝ) + 1 ≤ (scan hd K (origins i j x) ω : ℝ) := by
      exact_mod_cast scan_covers hd K (origins i j x) ω p
    exact (norm_sub_le_norm_sub_add_norm_sub _ v x).trans
      ((add_le_add (atStart_bound hd i j hl hp K A ω v p) (origins_bound hij x p)).trans h)

#print axioms origins_bound
#print axioms allocation_fixed
#print axioms step_bound
#print axioms atStart_bound
#print axioms allocation_bound
end Paper1Tail.Square
end
