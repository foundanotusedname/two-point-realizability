import Pilot.Paper1Tail.QuartetSwitchGeometry
import Pilot.Paper1Tail.QuartetTile
import Pilot.Paper1Tail.QuartetDecay

/-! The four offsets of a square are distinct and fit inside the unit box.
The site decomposition into a reserved start, a row and a column is unique. -/
open Finset Paper1Full.Resampling Paper1Full.RiskSummability Paper1Tail.Pairing Paper1Tail.QuartetSwitch
noncomputable section
namespace Paper1Tail.Square
variable {d : ℕ} {i j : Fin d}

def step (i : Fin d) (b : Bool) : Grid d := if b then unitVec i else 0

def offset (i j : Fin d) (p : Bool × Bool) := step i p.1 + step j p.2

def tiles (i j : Fin d) := Finset.univ.image (offset i j)

theorem offset_injective (hij : i ≠ j) : Function.Injective (offset i j) := by
  rintro ⟨a,b⟩ ⟨c,u⟩ h
  have hi := congrFun h i
  have hj := congrFun h j
  clear h
  cases a <;> cases b <;> cases c <;> cases u <;>
    norm_num [offset,step,unitVec,hij,Ne.symm hij] at hi hj ⊢

theorem tiles_card (hij : i ≠ j) : (tiles i j).card = 4 := by
  rw [tiles,card_image_of_injective _ (offset_injective hij),card_univ]
  decide

theorem tiles_mem {u : Grid d} : u ∈ tiles i j ↔ ∃ p, offset i j p = u := by
  simp [tiles]

theorem tiles_box (hij : i ≠ j) : tiles i j ⊆ box d 1 := by
  intro u hu
  obtain ⟨⟨a,b⟩,rfl⟩ := tiles_mem.mp hu
  apply (box_mem _).mpr
  intro k
  by_cases hk : k = i
  · subst k
    cases a <;> cases b <;> norm_num [offset,step,unitVec,hij]
  · cases a <;> cases b <;> by_cases hj : k = j <;> norm_num [offset,step,unitVec,hk,hj,Ne.symm hij]

theorem axis_norm (i : Fin d) : ‖unitVec i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro j
  by_cases h : j = i <;> simp [unitVec,h]

theorem tile_index (hij : i ≠ j) {ω : Sample d} {x : Grid d} {p q : Bool × Bool}
    (ha : ω ∈ reserved (x - offset i j p)) (hb : ω ∈ reserved (x - offset i j q)) : p = q :=
  offset_injective hij (tile_unique (tiles_box hij (tiles_mem.mpr ⟨_,rfl⟩))
    (tiles_box hij (tiles_mem.mpr ⟨_,rfl⟩)) ha hb)

#print axioms offset_injective
#print axioms tiles_card
#print axioms tiles_mem
#print axioms tiles_box
#print axioms axis_norm
#print axioms tile_index
end Paper1Tail.Square
end
