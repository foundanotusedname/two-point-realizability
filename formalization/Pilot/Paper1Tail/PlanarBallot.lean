import Pilot.Paper1Tail.PlanarLatticeLottery
import Pilot.Paper1Tail.PlanarLottery

/-! The actual lattice lottery. Slots are indexed by the bottom centers,
while the shared marks are indexed by parent centers and relative offsets. -/
open MeasureTheory Set Paper1Phase.FluxReal Paper1Full.Resampling
open scoped Real
noncomputable section
namespace Paper1Tail.Planar.Lattice
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable (B : ℝ) (r : Priorities)

def level (u : Pool Site) (c : Fin 4) (x : Site) :=
  slot (voter B r x) (offset B r x) (options B r x) (weight B r x) c u

def ballot (u : Pool Site) (c : Fin 4) := winner (children B r) (voteMass B r) c u

def keeps (u : Pool Site) (c : Fin 4) (x : Site) (j : ℕ) :=
  active (liftStep B r) (ballot B r u c) x j

def exits (u : Pool Site) (c : Fin 4) (x : Site) (j : ℕ) :=
  retiring (liftStep B r) (ballot B r u c) x j

def completed (u : Pool Site) := ∀ x c, ∃ j,
  fails (offset B r x) (options B r x) (weight B r x) j (readLine (voter B r x) c u)

variable {B r} (hr : regular B r) (hB : 100 ≤ B)
include hr hB

theorem completed_ae : ∀ᵐ u ∂poolLaw Site, completed B r u := by
  refine ae_all_iff.mpr fun x => slots_exit_ae (voter B r x) (offset B r x) (options B r x)
    (weight B r x) (area B r x) (area_pos hB hr x) (offset_mem r hB x) (weight_nonneg B r x)
    (weight_self B r x) (weight_total r hB x) (by positivity : 0 < π/16) (by linarith : 0 < B) ?_
    (fun j => (area_bounds hB hr x j).1)
  have hh := (area_bounds hB hr x 0).2
  rw [pow_zero,mul_one] at hh
  linarith

theorem level_tail (x : Site) (j : ℕ) (c : Fin 4) :
    (poolLaw Site).real {u | j ≤ level B r u c x} ≤ 64 * penalty j := by
  refine slot_bound (voter B r x) (offset B r x) (options B r x) (weight B r x) (area B r x)
    (area_pos hB hr x) (offset_mem r hB x) (weight_nonneg B r x) (weight_self B r x)
    (weight_total r hB x) (by positivity : 0 < π/16) (by linarith : 0 < B) ?_
    (fun n => (area_bounds hB hr x n).1) c j
  have hh := (area_bounds hB hr x 0).2
  rw [pow_zero,mul_one] at hh
  linarith

variable {u : Pool Site} (hu : ∀ i, u i ∈ Ico (0:ℝ) 1) (c : Fin 4)
include hu

theorem ballot_child (j : ℕ) (y : Site) (hy : mesh point B r (j+2) y) :
    mesh point B r (j+1) (ballot B r u c j y) ∧ liftStep B r j (ballot B r u c j y) = y := by
  have hv := winner_mem (children B r) (voteMass B r) c u hu (pos_vote hr hB hy)
  have hh := And.intro (child_mesh hr hv) (child_parent r hB hv)
  rw [add_sub_cancel] at hh
  exact hh

theorem ballot_exits (q : Bottom B r) (j : ℕ) :
    exits B r u c q.val j ↔ u ∈ leaves (voter B r q.val) (offset B r q.val)
      (options B r q.val) (weight B r q.val) c j := by
  have hv : boss (liftStep B r) q.val = voter B r q.val := funext fun n => branch_eq hr q (n+1)
  have hi : childOffset (liftStep B r) q.val = offset B r q.val := by
    funext n
    rw [childOffset,hv,branch_eq hr q,offset,branch]
  have hs : lineTable (liftStep B r) (children B r) q.val = options B r q.val := by
    funext n
    rw [lineTable,hv,options]
  have hw : lineWeights (liftStep B r) (voteMass B r) q.val = weight B r q.val := by
    funext n
    rw [lineWeights,hv]
    rfl
  rw [← hs,← hw,← hi,← hv]
  apply retiring_iff _ _ _ _ _ hu
  intro n
  exact pos_vote hr hB (branch_mesh hr q (n+1))

theorem level_iff (hc : completed B r u) (q : Bottom B r) (j : ℕ) :
    level B r u c q.val = j ↔ exits B r u c q.val j := by
  rw [ballot_exits hr hB hu c q j,leaves_iff,and_iff_left (hc q.val c)]
  rfl

theorem level_injective (hc : completed B r u) (j : ℕ) (q t : Bottom B r)
    (hq : level B r u c q.val = j) (ht : level B r u c t.val = j)
    (he : ancestor B r (j+1) q.val = ancestor B r (j+1) t.val) : q = t := by
  rw [← branch_eq hr q,← branch_eq hr t] at he
  exact Subtype.ext (active_unique _ _ ((level_iff hr hB hu c hc q j).mp hq).1
    ((level_iff hr hB hu c hc t j).mp ht).1 he)

theorem exit_in_parent (hc : completed B r u) {j : ℕ} {y : Site} (hy : mesh point B r (j+2) y) :
    ∃ q : Bottom B r, level B r u c q.val = j ∧ ancestor B r (j+2) q.val = y := by
  let C (n : ℕ) := mesh point B r (n+1)
  have hs (z : Site) (_ : C j z) (_ : liftStep B r j z = y) :
      ∃ v, C j v ∧ liftStep B r j v = y ∧ v ≠ z := by
    have hv := winner_mem (children B r) (voteMass B r) c u hu (pos_vote hr hB hy)
    by_cases h : y+(winner (children B r) (voteMass B r) c u j y-y) = z
    · obtain ⟨v,hv',hne⟩ := another_child hr hB hy hv
      exact ⟨y+v,child_mesh hr hv',child_parent r hB hv',fun e => hne (add_left_cancel (e.trans h.symm))⟩
    · exact ⟨_,child_mesh hr hv,child_parent r hB hv,h⟩
  obtain ⟨x,hx,he,hp⟩ := sibling_exits (liftStep B r) (ballot B r u c) C
    (ballot_child hr hB hu c) (n:=j) hy hs
  let q : Bottom B r := ⟨x,hx⟩
  exact ⟨q,(level_iff hr hB hu c hc q j).mpr he,(branch_eq hr q (j+1)).symm.trans hp⟩

#print axioms completed_ae
#print axioms level_tail
#print axioms ballot_child
#print axioms ballot_exits
#print axioms level_iff
#print axioms level_injective
#print axioms exit_in_parent
end Paper1Tail.Planar.Lattice
end
