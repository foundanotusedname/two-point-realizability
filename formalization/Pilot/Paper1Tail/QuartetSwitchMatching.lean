import Pilot.Paper1Tail.QuartetSwitchTouch

/-! Replacing both first-round edges by their transversal edges preserves
exactly the matched domain, even on the exceptional input configurations. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} {i : Fin d} {D : Finset (Grid d)} {h : H → Grid d} {t : H → ℝ}
  {x y z : Grid d} {j : H} {b : Corner} {ω : SwitchField d H}
set_option maxHeartbeats 1600000

def partner (i : Fin d) (u x : Grid d) (b c : Corner) := x - vertex i u b + vertex i u c

theorem partner_back (i : Fin d) (u x : Grid d) (b c : Corner) :
    partner i u (partner i u x b c) c b = x := by simp [partner]

theorem touch_other (ha : ω ∈ touch D i m h t x j b) (c : Corner) :
    ω ∈ touch D i m h t (partner i (h j) x b c) j c := by
  simpa only [partner,touch,add_sub_cancel_right] using ha

theorem in_involved (ha : ω ∈ touch D i m h t x j b) : ω ∈ involved D i m h t x :=
  Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨b,ha⟩⟩

theorem first_at {a u : Grid d} (ha : ω.1 ∈ firstPair D i u a) (b : Corner) :
    ω.1 ∈ edge D (a + vertex i u b) (a + vertex i u (along b)) := by
  have hor (v : Grid d) (hv : nextMate D ω.1 0 v = v + unitVec i) : ω.1 ∈ edge D v (v+unitVec i) :=
    ⟨fun he => unit_ne i (add_left_cancel (he.symm.trans (add_zero v).symm)),0,hv⟩
  rcases b with ⟨b,c⟩
  cases b <;> cases c <;> simp only [vertex,along,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_true,if_false,zero_add,add_zero,← add_assoc]
  · exact hor _ ha.1
  · exact edge_symm D (hor _ ha.1)
  · exact hor _ ha.2
  · exact edge_symm D (hor _ ha.2)

theorem old_of_touch (ha : ω ∈ touch D i m h t x j b) :
    ω.1 ∈ edge D x (partner i (h j) x b (along b)) := by
  have he := first_at (ω:=ω) (D:=D) (i:=i) (u:=h j) (a:=x-vertex i (h j) b) ha.1 b
  rw [sub_add_cancel] at he
  exact he

theorem unaffected (ha : ω ∉ involved D i m h t x) (he : ω.1 ∈ edge D x y) :
    ω ∉ involved D i m h t y := by
  intro hb
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hj
  have hx := edge_unique D (edge_symm D he) (old_of_touch hb)
  apply ha
  rw [hx]
  exact in_involved (touch_other hb _)

def rewired (D : Finset (Grid d)) (i : Fin d) (m : ℕ) (h : H → Grid d) (t : H → ℝ)
    (x y : Grid d) := {ω : SwitchField d H | (ω ∉ involved D i m h t x ∧ ω.1 ∈ edge D x y) ∨
      ∃ j b, ω ∈ touch D i m h t x j b ∧ y = partner i (h j) x b (across b)}

theorem rewired_symm (he : ω ∈ rewired D i m h t x y) : ω ∈ rewired D i m h t y x := by
  rcases he with ⟨ha,hb⟩|⟨j,b,ha,rfl⟩
  · exact Or.inl ⟨unaffected ha hb,edge_symm D hb⟩
  · refine Or.inr ⟨j,across b,touch_other ha _,?_⟩
    rw [show across (across b) = b by simp [across],partner_back]

theorem rewired_unique (hm : ∀ j, h j ∈ box d m)
    (h₀ : ∀ j, h j ≠ 0) (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
    (he : ω ∈ rewired D i m h t x y) (hf : ω ∈ rewired D i m h t x z) : y = z := by
  rcases he with ⟨ha,hb⟩|⟨j,b,ha,rfl⟩ <;> rcases hf with ⟨hc,hd⟩|⟨k,c,hc,rfl⟩
  · exact edge_unique D hb hd
  · exact (ha (in_involved hc)).elim
  · exact (hc (in_involved ha)).elim
  · obtain ⟨rfl,hv⟩ := same_start hm ha hc
    have hbc := vertex_injective (h₀ j) (h₁ j) (h₂ j) (sub_right_injective hv)
    rw [hbc]

theorem same_domain : (∃ y, ω ∈ rewired D i m h t x y) ↔ ∃ y, ω.1 ∈ edge D x y := by
  constructor
  · rintro ⟨y,⟨_,he⟩|⟨j,b,ha,_⟩⟩
    · exact ⟨y,he⟩
    · exact ⟨_,old_of_touch ha⟩
  · rintro ⟨y,hy⟩
    by_cases ha : ω ∈ involved D i m h t x
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hj
      exact ⟨_,Or.inr ⟨j,b,hb,rfl⟩⟩
    · exact ⟨y,Or.inl ⟨ha,hy⟩⟩

theorem rewired_meas [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H] :
    MeasurableSet (rewired D i m h t x y) := by
  simp only [rewired,Set.setOf_or,Set.setOf_and,Set.setOf_exists]
  apply MeasurableSet.union
  · exact (MeasurableSet.iUnion (changed_meas x)).compl.inter (measurable_fst (edge_meas D x y))
  · refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun b => ?_
    exact (trigger_meas _ _ _ _ _ _ _).inter (MeasurableSet.const _)

#print axioms partner
#print axioms partner_back
#print axioms touch_other
#print axioms in_involved
#print axioms first_at
#print axioms old_of_touch
#print axioms unaffected
#print axioms rewired
#print axioms rewired_symm
#print axioms rewired_unique
#print axioms same_domain
#print axioms rewired_meas
end Paper1Tail.QuartetSwitch
end
