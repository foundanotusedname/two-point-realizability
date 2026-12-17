import Pilot.Paper1Tail.PlanarKernelCharge

/-! Transport of the three-recipient coefficients along an embedding.
All comparisons concern one actual triple and one source at a time. -/
open Paper1Tail.Kernel Finset
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {I K J : Type} (e : I ↪ K) (X : I → Plane) (Y : K → Plane)
  (R : I → J → Fin 3 → I) (R' : K → J → Fin 3 → K)
set_option maxHeartbeats 1100000

theorem displacement_embed {i : I} {p : J} (hi : Y (e i) = X i)
    (hr : ∀ t, R' (e i) p t = e (R i p t)) (hx : ∀ t, Y (e (R i p t)) = X (R i p t)) :
    displacement Y R' (e i) p = displacement X R i p := by
  funext t
  rw [displacement,displacement,hi,hr,hx]

variable [DecidableEq I] [DecidableEq K]

theorem arrows_embed {i : I} {p : J} (hi : Y (e i) = X i)
    (hr : ∀ t, R' (e i) p t = e (R i p t)) (hx : ∀ t, Y (e (R i p t)) = X (R i p t)) (j : I) :
    arrows R' (fun n b => bary (displacement Y R' n b)) (e i) p (e j) =
    arrows R (fun n b => bary (displacement X R n b)) i p j := by
  have hd := displacement_embed e X Y R R' hi hr hx
  rw [arrows,arrows]
  refine sum_congr rfl fun t _ => ?_
  simp only [hr,hd,e.injective.eq_iff]

#print axioms displacement_embed
#print axioms arrows_embed
end Paper1Tail.Planar.Bridge
end
