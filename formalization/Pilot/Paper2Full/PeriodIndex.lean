import Mathlib

/-!
# Reindexing independent draws by actual cells
-/

open Filter
noncomputable section
namespace Paper2.Period

variable {κ : Type} [Fintype κ]

def draw (c : κ) : ℕ := (Fintype.equivFin κ c).val

theorem draw_injective : Function.Injective (draw (κ := κ)) :=
  Fin.val_injective.comp (Fintype.equivFin κ).injective

theorem draw_sum (f : ℕ → ℝ) :
    ∑ c : κ, f (draw c) = ∑ j ∈ Finset.range (Fintype.card κ), f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.equivFin κ).sum_comp (fun j => f j.val)

abbrev Cells (d : Type) (K : ℕ) := d → Fin (K+1)

theorem cells_grow (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] :
    Tendsto (fun K : ℕ => Fintype.card (Cells d K)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro K
  let f : Fin (K+1) → Cells d K := fun j _ => j
  have hf : Function.Injective f := fun _ _ h => congrFun h (Classical.arbitrary d)
  have h := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_fin] at h
  exact (Nat.le_succ K).trans h

#print axioms draw
#print axioms draw_injective
#print axioms draw_sum
#print axioms cells_grow

end Paper2.Period
