import Pilot.Paper1Full.AnchorDensity
import Pilot.Paper1Tail.PivotalMeasurable

/-! A simultaneous round on the infinite lattice. Every anchor uses a
fixed array indexed by the entire cube, padding other cells with frozen zeros. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation Paper1Full.AnchorDensity
noncomputable section
namespace Paper1Tail.Pivotal
variable {d l : ℕ}

abbrev Tape (d l : ℕ) := Fin (Fintype.card (cube d l)) → ℝ

def offset (hl : 0 < l) (w : Grid d → ℝ) (a : Grid d) : cube d l :=
  ⟨a - anchor hl a w,displacement_mem hl a w⟩

def padded (hl : 0 < l) (w y : Grid d → ℝ) (z : Grid d) (i : cube d l) : ℝ :=
  if anchor hl (z+i.val) w = z then y (z+i.val) else 0

def stage (hl : 0 < l) (w y : Grid d → ℝ) (t : Grid d → Tape d l) (a : Grid d) :=
  run (Fintype.card (cube d l)) (padded hl w y (anchor hl a w)) (t (anchor hl a w)) (offset hl w a)

theorem padded_range (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (z : Grid d) (i : cube d l) :
    0 ≤ padded hl w y z i ∧ padded hl w y z i ≤ 1 := by
  unfold padded
  split
  · exact hy _
  · exact ⟨le_rfl,zero_le_one⟩

theorem padded_read (hl : 0 < l) (w y : Grid d → ℝ) (a : Grid d) :
    padded hl w y (anchor hl a w) (offset hl w a) = y a := by
  simp [padded,offset]

theorem stage_range (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (t : Grid d → Tape d l) (a : Grid d) :
    0 ≤ stage hl w y t a ∧ stage hl w y t a ≤ 1 :=
  (run_spec (padded_range hl w hy (anchor hl a w)) _ (t (anchor hl a w))).1 _

theorem stage_frozen (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (t : Grid d → Tape d l) (a : Grid d)
    (ha : binary (y a)) : stage hl w y t a = y a := by
  refine Eq.trans ((run_spec (padded_range hl w hy (anchor hl a w)) _ (t (anchor hl a w))).2.2.1
    (offset hl w a) ?_) (padded_read hl w y a)
  rw [fractional,mem_filter,padded_read]
  rcases ha with h|h <;> simp [h]

theorem stage_entry (hl : 0 < l) (w y : Grid d → ℝ) (t : Grid d → Tape d l)
    (z : Grid d) (i : cube d l) (hi : anchor hl (z+i.val) w = z) :
    stage hl w y t (z+i.val) = run _ (padded hl w y z) (t z) i := by
  have he : offset hl w (z+i.val) = i := by
    apply Subtype.ext
    change z+i.val - anchor hl (z+i.val) w = i.val
    rw [hi,add_sub_cancel_left]
  rw [stage,he,hi]

theorem stage_unique (hl : 0 < l) (w : Grid d → ℝ) {y : Grid d → ℝ}
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (t : Grid d → Tape d l) (a b : Grid d)
    (h : anchor hl a w = anchor hl b w)
    (ha : 0 < stage hl w y t a ∧ stage hl w y t a < 1)
    (hb : 0 < stage hl w y t b ∧ stage hl w y t b < 1) : a = b := by
  let z := anchor hl b w
  have hs := cell_terminal (padded_range hl w hy z) (t z)
  have he : offset hl w a = offset hl w b := by
    refine Finset.card_le_one.mp hs _ (mem_filter.mpr ⟨mem_univ _,?_⟩) _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    · unfold stage at ha
      rw [h] at ha
      exact ha
    · exact hb
  have hv := congrArg Subtype.val he
  change a-anchor hl a w = b-anchor hl b w at hv
  rw [h] at hv
  simp only [sub_eq_add_neg] at hv
  exact add_right_cancel hv

#print axioms padded_range
#print axioms padded_read
#print axioms stage_range
#print axioms stage_frozen
#print axioms stage_entry
#print axioms stage_unique
end Paper1Tail.Pivotal
end
