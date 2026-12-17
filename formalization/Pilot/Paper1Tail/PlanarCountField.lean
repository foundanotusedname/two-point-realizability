import Pilot.Paper1Tail.PlanarCount
import Pilot.Paper1Tail.PlanarLattice

/-! Absolute lattice labels for four slots at each center. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Lattice.Field
abbrev N := Fin 4 × Site

def fiber (a : Site) := univ.image (fun c : Fin 4 => (c,a))

def move (d : Site) (i : N) : N := (i.1,d+i.2)

theorem fiber_card (a : Site) : (fiber a).card = 4 := by
  rw [fiber,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,Fintype.card_fin]

theorem fiber_mem {a : Site} {i : N} : i ∈ fiber a ↔ i.2 = a := by
  rcases i with ⟨c,y⟩
  simp [fiber,eq_comm]

theorem move_injective (d : Site) : Function.Injective (move d) := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change d+i.2 = d+j.2 at h₂
  exact Prod.ext h₁ (add_left_cancel h₂)

theorem fiber_shift (d a : Site) : fiber (d+a) = (fiber a).image (move d) := by
  rw [fiber,fiber,image_image]
  rfl

#print axioms fiber_card
#print axioms fiber_mem
#print axioms move_injective
#print axioms fiber_shift
end Paper1Tail.Planar.Lattice.Field
end
