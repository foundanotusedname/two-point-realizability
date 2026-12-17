import Pilot.Paper1Tail.PlanarPromotion

/-! A parent uses exactly one draw per color. The representative of a
node is recovered by following the winners down to the original cells. -/
open MeasureTheory Set
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type}

theorem draw_ignores_default (a b : I) (w : I → ℝ) (l : List I) {u : ℝ}
    (hu : 0 ≤ u) (ht : u < (l.map w).sum) : drawList a w l u = drawList b w l u := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil] at ht; exact (not_lt.mpr hu ht).elim
  | cons i l ih =>
    rw [drawList,drawList]
    split
    next h => exact ih h
    next => rfl

theorem table_ignores_default (a b : I) (s : Finset I) (w : I → ℝ) (hz : 0 < ∑ i ∈ s, w i)
    {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : table a s w u = table b s w u := by
  classical
  unfold table pick
  apply draw_ignores_default _ _ _ _ hu.1
  rw [← List.sum_toFinset _ s.nodup_toList,Finset.toList_toFinset,← Finset.sum_div,div_self hz.ne']
  exact hu.2

theorem promoted_iff (a b : I) (s : Finset I) (w : I → ℝ) (hz : 0 < ∑ i ∈ s, w i)
    {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : u ∈ promoted a s w ↔ table b s w u = a := by
  change table a s w u = a ↔ _
  rw [table_ignores_default a b _ _ hz hu]

variable (U : ℕ → I → I) (W : ℕ → I → I)

def branch : ℕ → I → I
  | 0 => id
  | n+1 => fun x => U n (branch n x)

def champion : ℕ → I → I
  | 0 => id
  | n+1 => fun y => champion n (W n y)

def active (x : I) (n : ℕ) := ∀ j < n, W j (branch U (j+1) x) = branch U j x

def retiring (x : I) (n : ℕ) := active U W x n ∧ ¬active U W x (n+1)

theorem active_succ (x : I) (n : ℕ) : active U W x (n+1) ↔
    active U W x n ∧ W n (branch U (n+1) x) = branch U n x := by
  refine ⟨fun h => ⟨fun j hj => h j (by omega),h n (by omega)⟩,?_⟩
  rintro ⟨ha,he⟩ j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
  · exact ha _ h
  · exact he

theorem active_champion {x : I} {n : ℕ} (h : active U W x n) :
    champion W n (branch U n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨ha,hb⟩ := (active_succ U W x n).mp h
    change champion W n (W n (branch U (n+1) x)) = x
    rw [hb,ih ha]

theorem active_unique {x y : I} {n : ℕ} (hx : active U W x n) (hy : active U W y n)
    (hn : branch U n x = branch U n y) : x = y :=
  (active_champion U W hx).symm.trans ((congrArg (champion W n) hn).trans (active_champion U W hy))

variable (C : ℕ → I → Prop) (hw : ∀ j y, C (j+1) y → C j (W j y) ∧ U j (W j y) = y)
include hw

theorem champion_spec {n : ℕ} {y : I} (hy : C n y) :
    C 0 (champion W n y) ∧ active U W (champion W n y) n ∧ branch U n (champion W n y) = y := by
  induction n generalizing y with
  | zero => exact ⟨hy,fun _ hj => by omega,rfl⟩
  | succ n ih =>
    obtain ⟨hv,hu⟩ := hw n y hy
    obtain ⟨hc,ha,hb⟩ := ih hv
    have he : branch U (n+1) (champion W n (W n y)) = y := (congrArg (U n) hb).trans hu
    rw [champion]
    exact ⟨hc,(active_succ U W _ _).mpr ⟨ha,by rw [he,hb]⟩,he⟩

theorem sibling_exits {n : ℕ} {y : I} (hy : C (n+1) y)
    (hs : ∀ z, C n z → U n z = y → ∃ v, C n v ∧ U n v = y ∧ v ≠ z) :
    ∃ x, C 0 x ∧ retiring U W x n ∧ branch U (n+1) x = y := by
  obtain ⟨v,hv,hu,hne⟩ := hs (W n y) (hw n y hy).1 (hw n y hy).2
  obtain ⟨hc,ha,hb⟩ := champion_spec U W C hw hv
  have he : branch U (n+1) (champion W n v) = y := (congrArg (U n) hb).trans hu
  refine ⟨champion W n v,hc,⟨ha,?_⟩,he⟩
  intro h
  have hh := ((active_succ U W _ _).mp h).2
  rw [he,hb] at hh
  exact hne hh.symm

#print axioms draw_ignores_default
#print axioms table_ignores_default
#print axioms promoted_iff
#print axioms active_succ
#print axioms active_champion
#print axioms active_unique
#print axioms champion_spec
#print axioms sibling_exits
end Paper1Tail.Planar
end
