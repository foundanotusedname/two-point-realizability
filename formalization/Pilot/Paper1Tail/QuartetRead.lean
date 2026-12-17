import Pilot.Paper1Tail.QuartetStage

/-! Translation, locality, and the positive-support mechanism for a prescribed edge. -/
open MeasureTheory Finset Function Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Tail.Pivotal
noncomputable section
namespace Paper1Tail.Pairing
variable {d l : ℕ} (hl : 0 < l) (w : Grid d → ℝ) (a : Grid d → Bool) (t : Grid d → Pick d l)

theorem pool_shift (z b : Grid d) : pool hl w a (b+z) = pool hl (shift b w) (shift b a) z := by
  ext i
  simp only [pool_mem,add_assoc,anchor_shift hl (z+i.val) b w,add_right_inj,shift]

theorem mate_shift (x b : Grid d) :
    mate hl w a t (b+x) = b + mate hl (shift b w) (shift b a) (shift b t) x := by
  rw [mate,offset_shift,anchor_shift,partner,pool_shift,add_assoc]
  rfl

theorem mate_local (w' : Grid d → ℝ) (a' : Grid d → Bool) (t' : Grid d → Pick d l) (x : Grid d)
    (hw : ∀ u ∈ box d (2*l), w (x+u) = w' (x+u))
    (ha : ∀ u ∈ box d l, a (x+u) = a' (x+u))
    (ht : ∀ u ∈ box d l, t (x+u) = t' (x+u)) : mate hl w a t x = mate hl w' a' t' x := by
  obtain ⟨hz,hc⟩ := cell_local hl x w w' hw
  have ho : offset hl w x = offset hl w' x := by
    apply Subtype.ext
    simp only [offset,hz]
  have he (i : cube d l) : x + (i.val - (offset hl w x).val) = anchor hl x w + i.val := by
    change x + (i.val - (x-anchor hl x w)) = _
    abel
  have ht' := ht _ (cube_diff (⟨0,cube_zero d hl⟩ : cube d l) (offset hl w x))
  rw [he] at ht'
  simp only [add_zero] at ht'
  have hp : pool hl w a (anchor hl x w) = pool hl w' a' (anchor hl x w') := by
    ext i
    have hm := (show i.val ∈ cell hl (anchor hl x w) w ↔ i.val ∈ cell hl (anchor hl x w') w' by rw [hc])
    simp only [cell,mem_filter,i.property,true_and] at hm
    have hv := ha _ (cube_diff i (offset hl w x))
    rw [he] at hv
    rw [pool_mem,pool_mem,hm,hv,hz]
  rw [mate,mate,partner,partner,hp,ho,ht',hz]

theorem mate_prescribed (x y : Grid d) (he : anchor hl x w = anchor hl y w)
    (hx : a x = true) (hy : a y = true) (hn : x ≠ y)
    (ht : t (anchor hl x w) = (offset hl w x,offset hl w y)) : mate hl w a t x = y := by
  have hi := (pool_read hl w a y).mpr hy
  rw [← he] at hi
  have hne : offset hl w x ≠ offset hl w y := by
    intro h
    have hv := congrArg Subtype.val h
    change x - anchor hl x w = y - anchor hl y w at hv
    rw [he] at hv
    simp only [sub_eq_add_neg] at hv
    exact hn (add_right_cancel hv)
  have h := (matching_spec _ _ _).2 ((pool_read hl w a x).mpr hx) hi hne
  simp only [mate,partner,ht,h]
  simp [offset,he]

#print axioms pool_shift
#print axioms mate_shift
#print axioms mate_local
#print axioms mate_prescribed
end Paper1Tail.Pairing
end
