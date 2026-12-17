import Std

/-! The last step of the radial reconstruction. Last coordinates of
integer labels are zero or differences of distinct coordinate vectors. -/
namespace TP.RadialRoots

variable {I X : Type} [DecidableEq I]

def unit (a z : I) : Int := if z = a then 1 else 0
def root (a b z : I) := unit a z - unit b z

theorem bounds (a b z : I) : -1 ≤ root a b z ∧ root a b z ≤ 1 := by
  unfold root unit
  split <;> split <;> omega

theorem cross {a b c d p q : I} (ha : a ≠ b) (hc : c ≠ d)
    (e : ∀ z, root a b z - root c d z = root p q z) : a = c ∨ b = d := by
  by_cases h : a = c
  · exact Or.inl h
  by_cases k : b = d
  · exact Or.inr k
  have ta := e a
  have td := e d
  by_cases u : a = d
  · have t := bounds p q a
    rw [← ta] at t
    subst d
    simp [root,unit,ha,h] at t
  have ap : a = p := by
    simp [root,unit,ha,h,u] at ta
    by_cases ep : a = p
    · exact ep
    simp [ep] at ta
    split at ta <;> omega
  have dp : d = p := by
    simp [root,unit,Ne.symm hc,Ne.symm k,Ne.symm u] at td
    by_cases ep : d = p
    · exact ep
    simp [ep] at td
    split at td <;> omega
  exact False.elim (u (ap.trans dp.symm))

omit [DecidableEq I] in
theorem alternative (f g : X → I) (h : ∀ x y, f x = f y ∨ g x = g y) :
    (∀ x y, f x = f y) ∨ (∀ x y, g x = g y) := by
  by_cases a : ∀ x y, f x = f y
  · exact Or.inl a
  apply Or.inr
  apply Classical.byContradiction
  intro b
  apply a
  intro x y
  apply Classical.byContradiction
  intro e
  apply b
  have gxy := (h x y).resolve_left e
  have c (z : X) : g x = g z := by
    rcases h x z with u|v
    · exact gxy.trans ((h y z).resolve_left (fun t => e (u.trans t.symm)))
    · exact v
  exact fun i j => (c i).symm.trans (c j)

theorem pure {f g : X → I} (hne : ∀ x, f x ≠ g x)
    (hd : ∀ x y, ∃ a b, ∀ z, root (f x) (g x) z - root (f y) (g y) z = root a b z) :
    (∀ x y, f x = f y) ∨ (∀ x y, g x = g y) := by
  apply alternative
  intro x y
  obtain ⟨p,q,h⟩ := hd x y
  exact cross (hne x) (hne y) h

/-- Zero labels are allowed. A global sign and one fixed shift
put the entire set of tails among the coordinate vectors. -/
theorem embed (f g : X → I) (defaultIndex : I)
    (hd : ∀ x y, ∃ a b, ∀ z, root (f x) (g x) z - root (f y) (g y) z = root a b z) :
    ∃ (s : Int) (j : I) (i : X → I), (s = 1 ∨ s = -1) ∧
      ∀ x z, s * root (f x) (g x) z + unit j z = unit (i x) z := by
  by_cases e : ∃ x, f x ≠ g x
  · obtain ⟨x,hx⟩ := e
    let U := {x : X // f x ≠ g x}
    let u : U := ⟨x,hx⟩
    have k := pure (f := fun v : U => f v.val) (g := fun v : U => g v.val)
      (fun v => v.property) (fun v w => hd v.val w.val)
    rcases k with h|h
    · refine ⟨-1,f x,fun y => if f y = g y then f x else g y,Or.inr rfl,?_⟩
      intro y z
      by_cases t : f y = g y
      · simp [root,t]
      · have v : f y = f x := h ⟨y,t⟩ u
        simp only [if_neg t]
        rw [root,v]
        omega
    · refine ⟨1,g x,fun y => if f y = g y then g x else f y,Or.inl rfl,?_⟩
      intro y z
      by_cases t : f y = g y
      · simp [root,t]
      · have v : g y = g x := h ⟨y,t⟩ u
        simp only [if_neg t]
        rw [root,v]
        omega
  · refine ⟨1,defaultIndex,fun _ => defaultIndex,Or.inl rfl,?_⟩
    intro x z
    have t : f x = g x := Classical.byContradiction (fun n => e ⟨x,n⟩)
    simp [root,t]

end TP.RadialRoots
