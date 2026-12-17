import Pilot.Paper1Tail.PivotalStage

/-! The round commutes with every translation, is jointly measurable and
reads only the present marks within 2l and previous values within l. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Tail.Pivotal
variable {d l : ℕ}

theorem offset_shift (hl : 0 < l) (w : Grid d → ℝ) (a b : Grid d) :
    offset hl w (b+a) = offset hl (shift b w) a := by
  apply Subtype.ext
  simp only [offset,anchor_shift,add_sub_add_left_eq_sub]

theorem padded_shift (hl : 0 < l) (w y : Grid d → ℝ) (z b : Grid d) :
    padded hl w y (b+z) = padded hl (shift b w) (shift b y) z := by
  funext i
  simp only [padded,add_assoc,anchor_shift hl (z+i.val) b w,add_right_inj,shift]

theorem stage_shift (hl : 0 < l) (w y : Grid d → ℝ) (t : Grid d → Tape d l) (a b : Grid d) :
    stage hl w y t (b+a) = stage hl (shift b w) (shift b y) (shift b t) a := by
  rw [stage,offset_shift,anchor_shift,padded_shift]
  rfl

theorem cube_diff (i j : cube d l) : i.val-j.val ∈ box d l := by
  rw [box_mem]
  intro k
  have hi := (cube_mem _ _).mp i.property k
  have hj := (cube_mem _ _).mp j.property k
  rw [Pi.sub_apply]
  omega

theorem stage_local (hl : 0 < l) (w w' y y' : Grid d → ℝ) (t t' : Grid d → Tape d l) (a : Grid d)
    (hw : ∀ u ∈ box d (2*l), w (a+u) = w' (a+u))
    (hy : ∀ u ∈ box d l, y (a+u) = y' (a+u))
    (ht : ∀ u ∈ box d l, t (a+u) = t' (a+u)) : stage hl w y t a = stage hl w' y' t' a := by
  obtain ⟨ha,hc⟩ := cell_local hl a w w' hw
  have ho : offset hl w a = offset hl w' a := by
    apply Subtype.ext
    simp only [offset,ha]
  have he (i : cube d l) : a + (i.val - (offset hl w a).val) = anchor hl a w + i.val := by
    change a + (i.val - (a-anchor hl a w)) = _
    abel
  have ht' := ht _ (cube_diff (⟨0,cube_zero d hl⟩ : cube d l) (offset hl w a))
  rw [he] at ht'
  simp only [add_zero] at ht'
  have hp : padded hl w y (anchor hl a w) = padded hl w' y' (anchor hl a w') := by
    funext i
    have hm := (show i.val ∈ cell hl (anchor hl a w) w ↔ i.val ∈ cell hl (anchor hl a w') w' by rw [hc])
    simp only [cell,mem_filter,i.property,true_and] at hm
    have hv := hy _ (cube_diff i (offset hl w a))
    rw [he] at hv
    unfold padded
    exact if_congr hm (hv.trans (by rw [ha])) rfl
  rw [stage,stage,hp,ho,ht',ha]

#print axioms offset_shift
#print axioms padded_shift
#print axioms stage_shift
#print axioms cube_diff
#print axioms stage_local
end Paper1Tail.Pivotal
end
