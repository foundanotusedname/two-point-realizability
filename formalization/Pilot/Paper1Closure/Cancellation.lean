import Pilot.Paper1Closure.PositionRows
import Pilot.Paper1Closure.InsideRow

/-! Pointwise row cancellation in the refined partition. The full-box
matrix may have either sign off the diagonal. Its fixed row sum suffices. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Boxes.OldGroups Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ α : ℝ} {w : Tape d}

theorem outside_retained (hd : 2 ≤ d) (hn : 0 < n) (hw : ∀ q, (available r w q).Nonempty)
    (h : ¬inSpill α n r w) :
    (∑' y, outside (axis d 0) (axis d 1) (piece α n r w) 0 y) = -(1/(3*(n:ℝ))) := by
  have hm := piece_member hn hw α
  have hs (x y : Grid d) (hy : y ∈ piece α n r w x) : piece α n r w y = piece α n r w x :=
    piece_const hn hw hy
  let c := cellOwner r w 0
  let A := region r w c
  have hx : (0 : Grid d) ∈ A := (in_region hw).mpr rfl
  have hk : corner n c 0 ∈ kept α n c A := by
    by_contra he
    exact h ((in_leftover hn hx).mpr he)
  have he : piece α n r w 0 = tile n (corner n c 0) := if_pos hk
  rw [outside_total _ _ hm hs,he,tile_boundary hd hn,tile_card,Nat.cast_pow]
  have hn' : (0:ℝ) < n := by positivity
  field_simp
  ring

theorem outside_retained_norm (hd : 2 ≤ d) (hn : 0 < n) (hw : ∀ q, (available r w q).Nonempty)
    (h : ¬inSpill α n r w) :
    (∑' y, |outside (axis d 0) (axis d 1) (piece α n r w) 0 y|) = 1/(3*(n:ℝ)) := by
  simp_rw [fun y => abs_of_nonpos (outside_nonpos (axis d 0) (axis d 1) (piece α n r w) 0 y)]
  rw [tsum_neg,outside_retained hd hn hw h,neg_neg]

variable [NeZero n]

def insideScore (μ : Measure (Field d)) (φ : ℝ) (hn : 0 < n) (r : ℕ) (w : Tape d) (h : Grid d) :=
  Mixed.score (byPosition h (correctedMoment (n:=n) μ (FlowInput.cubeLaw φ d n) φ))
    (atSite (min φ (1-φ)) hn r 0 w)

def conditionalRow (μ : Measure (Field d)) (φ : ℝ) (hn : 0 < n) (r : ℕ) (w : Tape d) (h : Grid d) :=
  let a := min φ (1-φ)
  let P := piece a n r w
  if 0 ∈ leftover a n (cellOwner r w 0) (region r w (cellOwner r w 0)) then
    uniformRow (axis d 0) (axis d 1) φ P 0 h
  else insideScore μ φ hn r w h + outside (axis d 0) (axis d 1) P 0 h

theorem conditionalRow_sum (μ : Measure (Field d)) [IsProbabilityMeasure μ]
    (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (hn : 0 < n) (hscale : 8/min φ (1-φ) ≤ (n:ℝ))
    (hw : ∀ q, (available r w q).Nonempty) (hcard : 2 ≤ (piece (min φ (1-φ)) n r w 0).card) :
    (∑' h, conditionalRow μ φ hn r w h) = 0 := by
  let a := min φ (1-φ)
  let c := cellOwner r w 0
  let A := region r w c
  let P := piece a n r w
  have hm : ∀ x, x ∈ P x := piece_member hn hw a
  have hs (x y : Grid d) (hy : y ∈ P x) : P y = P x := piece_const hn hw hy
  by_cases h : (0 : Grid d) ∈ leftover a n c A
  · have he (z) : conditionalRow μ φ hn r w z = uniformRow (axis d 0) (axis d 1) φ P 0 z := if_pos h
    simp_rw [he]
    exact uniformRow_sum _ _ φ hm hs 0 hcard
  · have hx : (0 : Grid d) ∈ A := (in_region hw).mpr rfl
    have hk : corner n c 0 ∈ kept a n c A := by
      by_contra he
      exact h ((in_leftover hn hx).mpr he)
    let i := relative hn c (0 : Grid d)
    let D := correctedMoment (n:=n) μ (FlowInput.cubeLaw φ d n) φ
    have ht : atSite a hn r 0 w = some ((),i) := if_pos hk
    have he (z) : conditionalRow μ φ hn r w z = byPosition z D () i + outside (axis d 0) (axis d 1) P 0 z := by
      have he' : conditionalRow μ φ hn r w z = insideScore μ φ hn r w z + outside (axis d 0) (axis d 1) P 0 z := if_neg h
      rw [he',insideScore,show atSite (min φ (1-φ)) hn r 0 w = some ((),i) from ht]
      rfl
    have hi : Summable (fun z => byPosition z D () i) :=
      summable_of_ne_finset_zero (s:=offsets d n) (position_support D i)
    have ho : Summable (outside (axis d 0) (axis d 1) P 0) :=
      summable_of_ne_finset_zero (outside_support hm hs 0)
    have hz : (∑' z, outside (axis d 0) (axis d 1) P 0 z) = -(1/(3*(n:ℝ))) :=
      outside_retained hd hn hw (show ¬inSpill a n r w from h)
    simp_rw [he]
    rw [hi.tsum_add ho,hz,position_total]
    exact (congrArg (fun x : ℝ => x + -(1/(3*(n:ℝ)))) (averaged_box_row μ hd hp hq hscale i)).trans
      (add_neg_cancel _)

#print axioms outside_retained
#print axioms outside_retained_norm
#print axioms insideScore
#print axioms conditionalRow
#print axioms conditionalRow_sum
end Paper1.Closure.Refined
end
