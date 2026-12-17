import Pilot.Paper2Full.RadialInfinity
import Pilot.Paper2Full.RadialSorted
import Pilot.Paper2Full.RadialView
import Pilot.Paper2Full.RadialLocalCount

/-! Padding the sorted sample at infinity gives a measurable map into a
fixed compact space for all particle numbers and all box sizes. -/
open Set MeasureTheory Metric Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped Classical OnePoint
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2200000
variable {d n : ℕ}

def orderedTuple (x : Fin n → Space d) (i : Fin n) : Space d :=
  x (radialPerm (fun j => ‖x j‖) i)

theorem ordered_count (x : Fin n → Space d) (R : ℝ) :
    Fintype.card {i // ‖orderedTuple x i‖ ≤ R} = localN (closedBall 0 R) x := by
  let σ := radialPerm (fun j => ‖x j‖)
  let f := fun i => if ‖x i‖ ≤ R then (1:ℕ) else 0
  have he : (∑ i, f (σ i)) = ∑ i, f i := Equiv.sum_comp σ f
  simpa [f,σ,orderedTuple,localN,mem_closedBall,dist_zero_right,
    Fintype.card_subtype,Finset.sum_boole] using he

theorem ordered_tail (x : Fin n → Space d) (i : Fin n) (R : ℝ)
    (hi : localN (closedBall 0 R) x ≤ i.val) : R < ‖orderedTuple x i‖ := by
  rw [← ordered_count] at hi
  have hmono : Monotone (fun k => ‖orderedTuple x k‖) := perm_order (fun j => ‖x j‖)
  exact lt_of_not_ge fun h => (not_lt_of_ge hi)
    ((Tuple.lt_card_le_iff_apply_le_of_monotone _ R hmono i).mpr h)

def slots (x : Box (Space d)) : Listings d := fun i =>
  if h : i < x.1 then OnePoint.some (orderedTuple x.2 ⟨i,h⟩) else OnePoint.infty

theorem slots_measurable (d : ℕ) : Measurable (slots (d:=d)) := by
  apply on_strata
  intro n
  apply measurable_pi_lambda
  intro i
  by_cases hi : i < n
  · have hr : Measurable (fun x : Fin n → Space d => fun j => ‖x j‖) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j).norm
    have hp := permute_measurable hr (measurable_id (α:=Fin n → Space d)) ⟨i,hi⟩
    simp only [slots,dif_pos hi]
    exact OnePoint.continuous_coe.measurable.comp hp
  · simp only [slots,dif_neg hi]
    exact measurable_const

def safeListings (d : ℕ) (L : ℕ → ℕ) : Set (Listings d) :=
  {u | ∀ k i : ℕ, L k ≤ i → u i ∉ OnePoint.some '' ball 0 ((k:ℝ)+1)}

theorem safe_closed (d : ℕ) (L : ℕ → ℕ) : IsClosed (safeListings d L) := by
  unfold safeListings
  simp only [setOf_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  have h : IsOpen (OnePoint.some '' ball (0 : Space d) ((k:ℝ)+1)) := OnePoint.isOpen_image_coe.mpr isOpen_ball
  exact h.isClosed_compl.preimage (show Continuous (fun u : Listings d => u i) from continuous_apply i)

theorem slots_safe (x : Box (Space d)) (L : ℕ → ℕ)
    (h : ∀ k : ℕ, localN (closedBall 0 ((k:ℝ)+1)) x.2 < L k) : slots x ∈ safeListings d L := by
  intro k i hi
  unfold slots
  split_ifs with hx
  · rintro ⟨z,hz,he⟩
    have hz' : z = orderedTuple x.2 ⟨i,hx⟩ := OnePoint.coe_injective he
    rw [hz',mem_ball,dist_zero_right] at hz
    exact (not_lt_of_ge (ordered_tail x.2 ⟨i,hx⟩ ((k:ℝ)+1) ((h k).le.trans hi)).le) hz
  · exact OnePoint.infty_not_mem_image_coe

#print axioms ordered_count
#print axioms ordered_tail
#print axioms slots_measurable
#print axioms safe_closed
#print axioms slots_safe
end Paper2.Selection
end
