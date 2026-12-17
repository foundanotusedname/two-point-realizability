import Pilot.Paper1Tail.PlanarCountField

/-! Equivariance of the conditional rounding algorithm for every input,
including marks where no exit occurs. No change of variables in law. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar.Lattice.Field
set_option maxHeartbeats 1600000
variable (k : ℕ) {d : Site} {L L' : N → ℕ} {P P' : N → Finset N} {β β' : N → N → ℝ}
  {b b' V V' ω ω' : N → ℝ} (hL : ∀ i, L (move d i) = L' i)
  (hP : ∀ i, P (move d i) = (P' i).image (move d))
  (hβ : ∀ i, ∀ j ∈ P' i, β (move d j) (move d i) = β' j i)
  (hb : ∀ i, b (move d i) = b' i) (hv : ∀ i, V (move d i) = V' i)
  (hw : ∀ i, ω (move d i) = ω' i)
include hP hβ hb hv hw

theorem stage_shift (n : ℕ) (i : N) : stage k P β b V ω n (move d i) = stage k P' β' b' V' ω' n i := by
  induction n generalizing i with
  | zero => rw [stage,stage,hb,hv,hw]
  | succ n ih =>
    have h : (∑ j ∈ P (move d i), β j (move d i) * stage k P β b V ω n j) =
        ∑ j ∈ P' i, β' j i * stage k P' β' b' V' ω' n j := by
      rw [hP,sum_image (move_injective d).injOn]
      exact sum_congr rfl fun j hj => congrArg₂ (· * ·) (hβ i j hj) (ih j)
    rw [stage,stage,hb,hv,hw,h]

include hL

theorem noise_shift (i : N) : noise k L P β b V (move d i) ω = noise k L' P' β' b' V' i ω' := by
  rw [noise,noise,hL,stage_shift k hP hβ hb hv hw]

theorem load_shift (i : N) : load k L P β b V (move d i) ω = load k L' P' β' b' V' i ω' := by
  rw [load,load,hb,hP,sum_image (move_injective d).injOn]
  exact congrArg (b' i - ·) (sum_congr rfl fun j hj =>
    congrArg₂ (· * ·) (hβ i j hj) (noise_shift k hL hP hβ hb hv hw j))

theorem count_shift (a : Site) : Planar.count k L P β b V (fiber (d+a)) ω =
    Planar.count k L' P' β' b' V' (fiber a) ω' := by
  rw [Planar.count,Planar.count,fiber_shift,sum_image (move_injective d).injOn]
  exact sum_congr rfl fun i _ => congrArg₂ (· + ·) (load_shift k hL hP hβ hb hv hw i)
    (noise_shift k hL hP hβ hb hv hw i)

#print axioms stage_shift
#print axioms noise_shift
#print axioms load_shift
#print axioms count_shift
end Paper1Tail.Planar.Lattice.Field
end
