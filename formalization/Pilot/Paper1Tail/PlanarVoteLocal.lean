import Pilot.Paper1Tail.PlanarSlots

/-! A complete vote reads weights only on its own list. Comparing two
histories through the first failure never requires eventual failure on
the second history as a hypothesis. -/
open MeasureTheory Finset
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} {w w' : I → ℝ} (d : I)

theorem drawList_congr (l : List I) (u : ℝ) (he : ∀ i ∈ l, w i = w' i) :
    drawList d w l u = drawList d w' l u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : ∀ i ∈ l, w i = w' i := fun i hi => he i (List.mem_cons_of_mem a hi)
    have hh : l.map w = l.map w' := List.map_congr_left h
    rw [drawList,drawList,hh,ih h]

theorem table_congr (s : Finset I) (u : ℝ) (he : ∀ i ∈ s, w i = w' i) :
    table d s w u = table d s w' u := by
  unfold table pick
  have hh : ∑ i ∈ s, w i = ∑ i ∈ s, w' i := Finset.sum_congr rfl he
  rw [hh]
  apply drawList_congr
  intro i hi
  rw [he i (mem_toList.mp hi)]

variable {i i' : ℕ → I} {s s' : ℕ → Finset I} {p p' : ℕ → I → ℝ} {ω ω' : ℕ → ℝ}

theorem fails_congr {n : ℕ} (hi : i n = i' n) (hs : s n = s' n)
    (hp : ∀ a ∈ s n, p n a = p' n a) (hu : ω n = ω' n) :
    fails i s p n ω ↔ fails i' s' p' n ω' := by
  simp only [fails,promoted,Set.mem_setOf_eq]
  rw [table_congr _ _ _ hp,hi,hs,hu]

theorem firstExit_congr (h : ∃ j, fails i s p j ω)
    (he : ∀ j ≤ firstExit i s p ω, fails i s p j ω ↔ fails i' s' p' j ω') :
    firstExit i s p ω = firstExit i' s' p' ω' := by
  have ha := (he _ le_rfl).mp (firstExit_spec i s p h)
  have hb := firstExit_le i' s' p' ha
  exact le_antisymm (firstExit_le i s p ((he _ hb).mpr (firstExit_spec i' s' p' ⟨_,ha⟩))) hb

#print axioms drawList_congr
#print axioms table_congr
#print axioms fails_congr
#print axioms firstExit_congr
end Paper1Tail.Planar
end
