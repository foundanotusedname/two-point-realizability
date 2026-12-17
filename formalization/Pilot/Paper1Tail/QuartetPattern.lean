import Pilot.Paper1Tail.QuartetRoot

/-! The four possible shapes of a group. A long quartet has two positive
endpoints and the two negative sites of a translated unit edge. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Tail.Request Paper1Tail.QuartetSwitch Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Square
set_option maxHeartbeats 1600000
variable {d K : ℕ} {i j : Fin d} {x h y : Grid d} {ω : Fields d} {A L : ℝ} {P : Grid d → ℝ}

def sites (i j : Fin d) : Kind d → Finset (Grid d)
  | .inl false => {0,unitVec i}
  | .inl true => {0,unitVec j}
  | .inr (v,none) => {0,v}
  | .inr (v,some u) => {0,v,u,u+unitVec i}

def charge : Kind d → Grid d → ℝ
  | .inr (v,some _), z => if z = 0 ∨ z = v then 1 else -1
  | _, z => if z = 0 then 1 else -1

theorem charge_values (g : Kind d) (z : Grid d) : charge g z = 1 ∨ charge g z = -1 := by
  rcases g with b|⟨v,_|u⟩ <;> simp only [charge] <;> split <;> simp

theorem sites_zero (i j : Fin d) (g : Kind d) : 0 ∈ sites i j g := by
  rcases g with (_|_)|⟨v,_|u⟩ <;> simp [sites]

theorem long_apart (hl : 200000 ≤ L) (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖)
    {v : Grid d × Option (Grid d)} (hg : ω ∈ root i j K A L P (.inr v) x) : apart (0,v) := by
  rcases hg with h|h
  · exact (chosen_bounds hl (axis_norm i) hp h).1
  · exact (chosen_bounds hl (axis_norm i) hp h).1

theorem quartet_distinct (i : Fin d) (ha : apart ((0:Grid d),h,some y)) :
    h ≠ 0 ∧ y ≠ 0 ∧ y ≠ h ∧ y+unitVec i ≠ 0 ∧ y+unitVec i ≠ h ∧ y+unitVec i ≠ y := by
  obtain ⟨hy,hh⟩ := ha.2 y rfl
  change 6 < ‖h-y‖ at hh
  refine ⟨neq_far ha.1,neq_far hy,(sub_ne_zero.mp (neq_far hh)).symm,?_,?_,?_⟩
  · intro he
    have h0 : y = -unitVec i := eq_neg_of_add_eq_zero_left he
    rw [h0,norm_neg] at hy
    linarith [axis_norm i]
  · intro he
    rw [← he,add_sub_cancel_left] at hh
    linarith [axis_norm i]
  · simpa using unit_ne i

theorem sites_balanced (hl : 200000 ≤ L) (hp : ∀ u, P u ≠ 0 → L ≤ ‖u‖)
    {g : Kind d} (hg : ω ∈ root i j K A L P g x) :
    (sites i j g).card ≤ 4 ∧ ∑ z ∈ sites i j g, charge g z = 0 := by
  rcases g with (_|_)|⟨v,_|u⟩
  · simp [sites,charge,unit_ne,Ne.symm (unit_ne i)]
  · simp [sites,charge,unit_ne,Ne.symm (unit_ne j)]
  · have hn : v ≠ 0 := neq_far (long_apart hl hp hg).1
    simp [sites,charge,hn,hn.symm]
  · obtain ⟨a,b,c,e,f,k⟩ := quartet_distinct i (long_apart hl hp hg)
    norm_num [sites,charge,a,a.symm,b,b.symm,c,c.symm,e,e.symm,f,f.symm,k,k.symm,unit_ne]

#print axioms charge_values
#print axioms sites_zero
#print axioms long_apart
#print axioms quartet_distinct
#print axioms sites_balanced
end Paper1Tail.Square
end
