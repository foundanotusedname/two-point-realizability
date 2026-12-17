import Pilot.Paper1Closure.CapacitySize
import Pilot.Paper1Closure.FiniteWindow
import Pilot.Paper1Closure.Unconditional
import Pilot.Paper1Closure.RowNorm

/-! Split the conditional row by the origin event, and keep both event
weights inside the integrals. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ : ℝ} {w : Tape d}

def bad (φ : ℝ) (d n r : ℕ) : Set (Tape d) := {w | inSpill (min φ (1-φ)) n r w}

def crossRow (φ : ℝ) (n r : ℕ) (w : Tape d) (y : Grid d) :=
  (bad φ d n r)ᶜ.indicator (fun z => outside (axis d 0) (axis d 1) (piece (min φ (1-φ)) n r z) 0 y) w

def spillRow (φ : ℝ) (n r : ℕ) (w : Tape d) (y : Grid d) :=
  (bad φ d n r).indicator (fun z => uniformRow (axis d 0) (axis d 1) φ (piece (min φ (1-φ)) n r z) 0 y) w

theorem bad_meas (φ : ℝ) (d n r : ℕ) : MeasurableSet (bad φ d n r) := spill_meas _ _ _ _

theorem cross_meas (φ : ℝ) (n r : ℕ) (y : Grid d) : Measurable (fun w => crossRow φ n r w y) := by
  let u := axis d 0
  let v := axis d 1
  let f (A B : Finset (Grid d)) := if B = A then 0 else -((between u v A B).card:ℝ)/(12*A.card*B.card)
  exact (geometry_meas (min φ (1-φ)) n r y f).indicator (bad_meas φ d n r).compl

theorem spill_measurable (φ : ℝ) (n r : ℕ) (y : Grid d) : Measurable (fun w => spillRow φ n r w y) := by
  let u := axis d 0
  let v := axis d 1
  let f (A B : Finset (Grid d)) := inside u v φ A 0 y +
    (if B = A then 0 else -((between u v A B).card:ℝ)/(12*A.card*B.card))
  exact (geometry_meas (min φ (1-φ)) n r y f).indicator (bad_meas φ d n r)

theorem event_norm (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (hn : 0 < n)
    (hw : ∀ q, (available r w q).Nonempty) (hc : FlowInput.feasible φ (piece (min φ (1-φ)) n r w 0)) :
    (∑' y, |crossRow φ n r w y|) = (bad φ d n r)ᶜ.indicator (fun _ => 1/(3*(n:ℝ))) w ∧
    (∑' y, |spillRow φ n r w y|) = (bad φ d n r).indicator (fun _ => 2*(φ*(1-φ))) w := by
  let a := min φ (1-φ)
  let P := piece a n r w
  have hm : ∀ x, x ∈ P x := piece_member hn hw a
  have hs (x y : Grid d) (h : y ∈ P x) : P y = P x := piece_const hn hw h
  by_cases h : w ∈ bad φ d n r
  · have h' : w ∉ (bad φ d n r)ᶜ := by simpa using h
    simp only [crossRow,spillRow,Set.indicator_of_not_mem h',Set.indicator_of_mem h,abs_zero,tsum_zero,true_and]
    exact row_abs hp hq hm hs 0 (feasible_card hd ⟨0,hm 0⟩ hc) hc
  · have h' : w ∈ (bad φ d n r)ᶜ := h
    simp only [crossRow,spillRow,Set.indicator_of_not_mem h,Set.indicator_of_mem h',abs_zero,tsum_zero,and_true]
    exact outside_retained_norm hd hn hw h

theorem event_support (hn : 0 < n) (φ : ℝ) (hw : ∀ q, (available r w q).Nonempty)
    (y : Grid d) (hy : y ∉ windowSet d n r) : crossRow φ n r w y = 0 ∧ spillRow φ n r w y = 0 := by
  have he := exterior_zero (φ:=φ) hn hw (min φ (1-φ)) y hy
  by_cases h : w ∈ bad φ d n r <;> simp [crossRow,spillRow,Set.indicator,h,he]

theorem split_row [NeZero n] (μ : Measure (Field d)) (φ : ℝ) (hn : 0 < n)
    (hw : ∀ q, (available r w q).Nonempty) (y : Grid d) :
    conditionalRow μ φ hn r w y = insideScore μ φ hn r w y + crossRow φ n r w y + spillRow φ n r w y := by
  let a := min φ (1-φ)
  let c := cellOwner r w 0
  let A := region r w c
  have hx : (0 : Grid d) ∈ A := (in_region hw).mpr rfl
  by_cases h : w ∈ bad φ d n r
  · have h0 : (0 : Grid d) ∈ leftover a n c A := h
    have hk := (in_leftover hn hx).mp h0
    have ht : atSite a hn r 0 w = none := if_neg hk
    have hi : insideScore μ φ hn r w y = 0 := by
      rw [insideScore,show atSite (min φ (1-φ)) hn r 0 w = none from ht]
      rfl
    simp only [hi,crossRow,spillRow,Set.indicator_of_mem h,Set.indicator_of_not_mem
      (show w ∉ (bad φ d n r)ᶜ by simpa using h),zero_add]
    exact if_pos h0
  · simp only [crossRow,spillRow,Set.indicator_of_not_mem h,Set.indicator_of_mem
      (show w ∈ (bad φ d n r)ᶜ from h),add_zero]
    exact if_neg (show (0 : Grid d) ∉ leftover a n c A from h)

#print axioms bad
#print axioms crossRow
#print axioms spillRow
#print axioms bad_meas
#print axioms cross_meas
#print axioms spill_measurable
#print axioms event_norm
#print axioms event_support
#print axioms split_row
end Paper1.Closure.Refined
end
