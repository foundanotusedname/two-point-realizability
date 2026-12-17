import Pilot.Paper1Closure.WholeRule
import Pilot.Paper1Boxes.Proposition

/-! Translation of the actual Boolean sampling rule, including the count and
rank indices used to draw a common subset for a piece. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1Full.Conservation (shift)
open Paper1.Closure.Voronoi Paper1.Closure.Tiling
open scoped Classical
noncomputable section
namespace Paper1.Closure.JoinedInput
variable {d : ℕ}

theorem rank_shift (u c x : Grid d) (A : Finset (Grid d)) (hx : x ∈ A) :
    (rank (u+c) (tr u A) (u+x) ((mem_tr u x A).mpr hx)).val = (rank c A x hx).val := by
  have he : (tr u A).filter (fun y => toLex (y-(u+c)) < toLex (u+x-(u+c))) =
      tr u (A.filter fun y => toLex (y-c) < toLex (x-c)) := by
    ext y
    obtain ⟨z,rfl⟩ : ∃ z, y = u+z := ⟨y-u,by abel⟩
    rw [mem_filter,mem_tr,mem_tr,mem_filter,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  simp only [rank,he,card_tr]

theorem draw_eq {N M : ℕ} (hn : N = M) (i : Fin N) (j : Fin M) (k : Fin (N+1)) (l : Fin (M+1))
    (hi : i.val = j.val) (hk : k.val = l.val) (w : AllMarks.Label) :
    decide (i ∈ w ⟨N,k⟩) = decide (j ∈ w ⟨M,l⟩) := by
  subst M
  rw [Fin.ext hi,Fin.ext hk]

theorem fill_shift (φ : ℝ) (u c x : Grid d) (A : Finset (Grid d)) (w : Grid d → Label) :
    fillAt φ (u+c) (tr u A) (u+x) w = fillAt φ c A x (shift u w) := by
  unfold fillAt draw
  by_cases hx : x ∈ A
  · rw [dif_pos ((mem_tr u x A).mpr hx),dif_pos hx]
    apply draw_eq (card_tr u A) _ _ _ _ (rank_shift u c x A hx)
    have he := FlowInput.actual_shift φ A u (fun z => (w z).1.2)
    change FlowInput.actual φ A (fun z => (shift u w z).1.2) =
      FlowInput.actual φ (tr u A) (fun z => (w z).1.2) at he
    simp only [FlowInput.ticket,card_tr,he]
  · rw [dif_neg (mt (mem_tr u x A).mp hx),dif_neg hx]

theorem pick_shift (φ : ℝ) (r : ℕ) (u x : Grid d) (w : Grid d → Label) :
    pick φ r (u+x) w = pick φ r x (shift u w) := by
  let t := fun z => (w z).1.1
  let c := cellOwner r (fun z => t (u+z)) x
  change fillAt φ (cellOwner r t (u+x)) (region r t (cellOwner r t (u+x))) (u+x) w =
    fillAt φ c (region r (fun z => t (u+z)) c) x (shift u w)
  rw [← cell_shift r t u x,region_tr,fill_shift]

theorem pick_from_root (φ : ℝ) (r : ℕ) (w : Grid d → Label) (x : Grid d) :
    process (pick φ r 0) w x = pick φ r x w := by
  simpa [process] using (pick_shift φ r x 0 w).symm

#print axioms rank_shift
#print axioms draw_eq
#print axioms fill_shift
#print axioms pick_shift
#print axioms pick_from_root
end Paper1.Closure.JoinedInput
end
