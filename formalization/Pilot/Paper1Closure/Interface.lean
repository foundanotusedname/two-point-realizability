import Pilot.Paper1Closure.CountMoments

/-! Interface balance for an arbitrary partition of the infinite lattice.
Only the finitely many pieces meeting endpoints of edges incident to the
reference piece enter the cancellation. -/
open Finset Paper1Full.Resampling Paper1Phase.FluxReal
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {A B : Finset (Grid d)} {u v : Grid d}

def touched (u v : Grid d) (A : Finset (Grid d)) :=
  (edges u v A).biUnion fun e => {e.1, target u v e}

theorem endpoints (u v : Grid d) : A ⊆ touched u v A := by
  intro x hx
  exact mem_biUnion.mpr ⟨(x,true),(incident A hx true).1,by simp⟩

theorem weight_vanish {e : Edge d} (h : e ∉ edges u v A) : weight u v A e = 0 := by
  simp [weight,h]

theorem weight_cross_local (u v : Grid d) (h : Disjoint A B) :
    (∑ e ∈ edges u v A, weight u v A e * weight u v B e) =
      -((between u v A B).card:ℝ) := by
  rw [← weight_cross u v h]
  exact sum_subset subset_union_left fun e _ he => by rw [weight_vanish he,zero_mul]

variable {P : Grid d → Finset (Grid d)}

def neighbors (u v : Grid d) (P : Grid d → Finset (Grid d)) (A : Finset (Grid d)) :=
  (touched u v A).image P

theorem unique_piece (hP : ∀ x, x ∈ P x) (hs : ∀ x y, y ∈ P x → P y = P x)
    {x : Grid d} (hx : x ∈ touched u v A) :
    (∑ B ∈ neighbors u v P A, if x ∈ B then (1:ℝ) else 0) = 1 := by
  rw [neighbors,sum_eq_single_of_mem (P x) (mem_image_of_mem P hx)]
  · simp [hP]
  · intro B hb hne
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact if_neg (fun hx => hne (hs b x hx).symm)

theorem weight_total (hP : ∀ x, x ∈ P x) (hs : ∀ x y, y ∈ P x → P y = P x)
    {e : Edge d} (he : e ∈ edges u v A) :
    (∑ B ∈ neighbors u v P A, weight u v B e) = 0 := by
  have hl : e.1 ∈ touched u v A := mem_biUnion.mpr ⟨e,he,by simp⟩
  have hr : target u v e ∈ touched u v A := mem_biUnion.mpr ⟨e,he,by simp⟩
  simp_rw [sign_off,sign]
  rw [sum_sub_distrib,unique_piece hP hs hl,unique_piece hP hs hr,sub_self]

theorem pieces_disjoint (hs : ∀ x y, y ∈ P x → P y = P x)
    (x y : Grid d) (hne : P x ≠ P y) : Disjoint (P x) (P y) := by
  apply disjoint_left.mpr
  intro z hx hy
  exact hne ((hs x z hx).symm.trans (hs y z hy))

theorem interface_balance (u v : Grid d) (hP : ∀ x, x ∈ P x)
    (hs : ∀ x y, y ∈ P x → P y = P x) (x : Grid d) :
    (∑ B ∈ (neighbors u v P (P x)).erase (P x), ((between u v (P x) B).card:ℝ)) =
      (boundarySize u v (P x):ℝ) := by
  let D := neighbors u v P (P x)
  let f := fun B => ∑ e ∈ edges u v (P x), weight u v (P x) e * weight u v B e
  have hx : P x ∈ D := mem_image_of_mem P (endpoints u v (hP x))
  have hz : (∑ B ∈ D, f B) = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro e he
    rw [← mul_sum,weight_total hP hs he,mul_zero]
  have hs1 : (∑ B ∈ D.erase (P x), f B) + f (P x) = 0 := (sum_erase_add _ f hx).trans hz
  have hs2 : (∑ B ∈ D.erase (P x), f B) =
      -(∑ B ∈ D.erase (P x), ((between u v (P x) B).card:ℝ)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro B hb
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb'
    exact weight_cross_local u v (pieces_disjoint hs x y (Ne.symm hne))
  rw [hs2,show f (P x) = (boundarySize u v (P x):ℝ) from weight_self u v (P x)] at hs1
  change (∑ B ∈ D.erase (P x), ((between u v (P x) B).card:ℝ)) = _
  linarith

#print axioms touched
#print axioms endpoints
#print axioms weight_vanish
#print axioms weight_cross_local
#print axioms neighbors
#print axioms unique_piece
#print axioms weight_total
#print axioms pieces_disjoint
#print axioms interface_balance
end Paper1.Closure.Flow
end
