import Pilot.Paper1Tail.QuartetPairing
import Pilot.Paper1Tail.PivotalLocal
import Pilot.Paper1Tail.PivotalRead

/-! Match the active sites of each anchor cell in displacement coordinates.
No choice of absolute origin or global order enters the rule. -/
open MeasureTheory Finset Function Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Tail.Pivotal
noncomputable section
namespace Paper1Tail.Pairing
variable {d l : ℕ}

abbrev Pick (d l : ℕ) := (cube d l) × (cube d l)

def pool (hl : 0 < l) (w : Grid d → ℝ) (a : Grid d → Bool) (z : Grid d) :=
  univ.filter fun i : cube d l => anchor hl (z+i.val) w = z ∧ a (z+i.val) = true

def partner (hl : 0 < l) (w : Grid d → ℝ) (a : Grid d → Bool) (t : Grid d → Pick d l)
    (z : Grid d) := matching (pool hl w a z) (t z).1 (t z).2

def mate (hl : 0 < l) (w : Grid d → ℝ) (a : Grid d → Bool) (t : Grid d → Pick d l)
    (x : Grid d) : Grid d :=
  anchor hl x w + (partner hl w a t (anchor hl x w) (offset hl w x)).val

variable (hl : 0 < l) (w : Grid d → ℝ) (a : Grid d → Bool) (t : Grid d → Pick d l)

theorem pool_mem (z : Grid d) (i : cube d l) : i ∈ pool hl w a z ↔
    anchor hl (z+i.val) w = z ∧ a (z+i.val) = true := by simp [pool]

theorem pool_read (x : Grid d) : offset hl w x ∈ pool hl w a (anchor hl x w) ↔ a x = true := by
  simp [pool_mem,offset]

theorem partner_spec (z : Grid d) : covers (pool hl w a z) (partner hl w a t z) :=
  (matching_spec _ _ _).1

theorem mate_eq (x : Grid d) : mate hl w a t x = x ↔
    partner hl w a t (anchor hl x w) (offset hl w x) = offset hl w x := by
  rw [mate,Subtype.ext_iff]
  change _ ↔ _ = x - anchor hl x w
  rw [eq_sub_iff_add_eq,add_comm]

theorem mate_idle (x : Grid d) (hx : a x ≠ true) : mate hl w a t x = x :=
  (mate_eq hl w a t x).mpr ((partner_spec hl w a t _).2.1 _ (mt (pool_read hl w a x).mp hx))

theorem mate_active (x : Grid d) (hx : a x = true) :
    anchor hl (mate hl w a t x) w = anchor hl x w ∧ a (mate hl w a t x) = true :=
  (pool_mem hl w a _ _).mp (preserves (partner_spec hl w a t _) ((pool_read hl w a x).mpr hx))

theorem mate_involutive : Involutive (mate hl w a t) := by
  intro x
  by_cases hx : a x = true
  · have he := (mate_active hl w a t x hx).1
    have ho : offset hl w (mate hl w a t x) = partner hl w a t (anchor hl x w) (offset hl w x) := by
      apply Subtype.ext
      simp only [offset,he]
      rw [mate,add_sub_cancel_left]
      rfl
    rw [mate,he,ho,(partner_spec hl w a t (anchor hl x w)).1 (offset hl w x)]
    simp [offset]
  · rw [mate_idle hl w a t x hx,mate_idle hl w a t x hx]

theorem mate_unique (x y : Grid d) (he : anchor hl x w = anchor hl y w)
    (hx : a x = true) (hy : a y = true) (fx : mate hl w a t x = x) (fy : mate hl w a t y = y) :
    x = y := by
  have hi := (pool_read hl w a x).mpr hx
  have hf := (mate_eq hl w a t x).mp fx
  rw [he] at hi hf
  have ho := (partner_spec hl w a t _).2.2 _ hi _ ((pool_read hl w a y).mpr hy) hf
    ((mate_eq hl w a t y).mp fy)
  have hv := congrArg Subtype.val ho
  change x - anchor hl x w = y - anchor hl y w at hv
  rw [he] at hv
  simp only [sub_eq_add_neg] at hv
  exact add_right_cancel hv

theorem mate_range (x : Grid d) : mate hl w a t x - x ∈ box d l := by
  have hm := cube_diff (partner hl w a t (anchor hl x w) (offset hl w x)) (offset hl w x)
  rw [show mate hl w a t x - x = (partner hl w a t (anchor hl x w) (offset hl w x)).val -
      (offset hl w x).val by unfold mate offset; simp only; abel]
  exact hm

#print axioms pool_mem
#print axioms pool_read
#print axioms partner_spec
#print axioms mate_eq
#print axioms mate_idle
#print axioms mate_active
#print axioms mate_involutive
#print axioms mate_unique
#print axioms mate_range
end Paper1Tail.Pairing
end
