import Mathlib

/-! Lifting a compactly supported test along the unique coordinate in Fin 1. -/
open Set
namespace Paper2.Period
variable {d : Type}

theorem one_support {φ : (d → ℝ) → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (fun y : Fin 1 → d → ℝ => φ (y 0)) := by
  let F (x : d → ℝ) := fun _ : Fin 1 => x
  have hc : Continuous F := continuous_pi fun _ => continuous_id
  apply (hs.image hc).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hs.image hc).isClosed
  intro x hx
  refine ⟨x 0,subset_tsupport φ hx,?_⟩
  funext i
  exact congrArg x (Subsingleton.elim 0 i)

#print axioms one_support
end Paper2.Period
