import Pilot.Paper1Tail.PlanarArrows
import Pilot.Paper1Tail.PlanarEnergy
import Pilot.Paper1Tail.PlanarTriangle

/-! Candidate charges are exactly the signed kernels in the continuous
cell formula. The coordinate normalization can use any positive scale. -/
open Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {I J : Type} [DecidableEq I]

def displacement (x : I → Plane) (R : I → J → Fin 3 → I) (i : I) (p : J) : Triangle :=
  fun c => x (R i p c) - x i

theorem kernel_charge (P : I → Finset I) (A : Finset I) (R : I → J → Fin 3 → I)
    (x : I → Plane) (E : Set Plane) (hE : ∀ j, x j ∈ E ↔ j ∈ A)
    {i : I} {p : J} (hp : ∀ c, i ∈ P (R i p c)) {r : ℝ} (hr : 0 < r)
    {u : Triangle} (hu : Good u) (hx : ∀ c, x (R i p c) = x i + r • u c) :
    charge P (arrows R (fun a t => bary (displacement x R a t))) A i p =
      signedCell (templateOf u hu) r E (x i) := by
  classical
  have he : displacement x R i p = (fun c => r • u c) := by
    ext c : 1
    rw [displacement,hx,add_sub_cancel_left]
  rw [arrow_charge _ _ _ _ hp,signedCell,he]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [templateOf,Fin.cons_zero,Fin.cons_succ,smul_zero,add_zero,one_mul,neg_mul,
    Finset.sum_neg_distrib,← sub_eq_add_neg,bary_dilate u hr.ne']
  have h₀ (j) : cell E (x j) = if j ∈ A then 1 else 0 := by simp [cell,Set.indicator,hE]
  rw [h₀]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hx c,h₀]
  split <;> simp

#print axioms kernel_charge
end Paper1Tail.Planar
end
