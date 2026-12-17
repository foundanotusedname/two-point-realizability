import Pilot.Paper1Boxes.CellPartition

/-! All the finite choices commute with translations on the whole input
space, including configurations with ties and missing centers. -/
open Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.Transfer
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Balance
set_option maxHeartbeats 1500000
variable {d q : ℕ}

abbrev rollTape (u : Grid d) (w : Tape d) : Tape d := fun z => w (u+z)
abbrev rollFlow (u : Grid d) (f : Flow d q) : Flow d q := fun x y => f (u+x) (u+y)

theorem image_shift {A B : Finset (Grid d)} (u : Grid d) (h : ∀ x, x ∈ A ↔ u+x ∈ B) :
    B = A.image (u+·) := by
  ext y
  constructor
  · exact fun hy => mem_image.mpr ⟨y-u,(h _).mpr (by simpa using hy),by abel⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (h x).mp hx

theorem shifted_rel {A B : Finset (Grid d)} (u b : Grid d) (h : B = A.image (u+·)) :
    relSet (u+b) B = relSet b A := by
  rw [h,relSet,relSet,image_image]
  apply image_congr
  intro x _
  dsimp only [Function.comp_apply]
  abel

theorem cell_shift (r : ℕ) (w : Tape d) (u b : Grid d) :
    cell r w (u+b) = (cell r (rollTape u w) b).image (u+·) := by
  apply image_shift
  intro x
  simp only [cell,mem_filter,ball_iff,rollTape,add_sub_add_left_eq_sub]
  rw [← owner_shift r w u x,add_right_inj]

theorem nbr_shift (r : ℕ) (w : Tape d) (u b : Grid d) :
    nbr r w (u+b) = (nbr r (rollTape u w) b).image (u+·) := by
  apply image_shift
  intro x
  simp only [nbr,mem_erase,nearby,mem_filter,ball_iff,rollTape,stationary,
    add_sub_add_left_eq_sub,ne_eq,add_right_inj]

theorem amount_shift (r : ℕ) (w : Tape d) (f : Flow d q) (u b c : Grid d) :
    amount r w f (u+b) (u+c) = amount r (rollTape u w) (rollFlow u f) b c := by
  unfold amount between
  rw [cell_shift r w u b,cell_shift r w u c]
  have hi : Function.Injective (u+·) := fun _ _ he => add_left_cancel he
  rw [sum_image hi.injOn]
  apply congrArg ZMod.val
  apply sum_congr rfl
  intro x _
  rw [sum_image hi.injOn]

theorem dispatch_shift (r : ℕ) (w : Tape d) (f : Flow d q) (u b : Grid d) :
    dispatch r w f (u+b) = dispatch r (rollTape u w) (rollFlow u f) b := by
  simp only [dispatch,shifted_rel u b (nbr_shift r w u b),shifted_rel u b (cell_shift r w u b)]
  apply congrArg (table (relSet b (nbr r (rollTape u w) b)) (relSet b (cell r (rollTape u w) b)))
  funext z
  rw [add_assoc u b z,amount_shift r w f u b (b+z)]

theorem sent_shift (r : ℕ) (w : Tape d) (f : Flow d q) (u b c x : Grid d) :
    u+x ∈ sent r w f (u+b) (u+c) ↔ x ∈ sent r (rollTape u w) (rollFlow u f) b c := by
  rw [sent_mem,sent_mem,dispatch_shift,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]

theorem regroup_shift (r : ℕ) (w : Tape d) (f : Flow d q) (u b : Grid d) :
    regroup r w f (u+b) = (regroup r (rollTape u w) (rollFlow u f) b).image (u+·) := by
  apply image_shift
  intro x
  rw [regroup,regroup,nbr_shift r w u b,cell_shift r w u b]
  simp only [mem_union,mem_sdiff,mem_biUnion,mem_image,add_right_inj,exists_exists_and_eq_and,
    exists_eq_right, and_true,sent_shift]

theorem claims_shift (r : ℕ) (w : Tape d) (f : Flow d q) (u x b : Grid d) :
    claims r w f (u+x) (u+b) ↔ claims r (rollTape u w) (rollFlow u f) x b := by
  unfold claims
  rw [regroup_shift r w f u b,← stationary _ w u b]
  simp [rollTape]

theorem target_shift (r : ℕ) (w : Tape d) (f : Flow d q) (u x : Grid d) :
    target r w f (u+x) = u + target r (rollTape u w) (rollFlow u f) x := by
  simp only [target,add_assoc,claims_shift]

theorem old_shift (r : ℕ) (w : Tape d) (f : Flow d q) (u x : Grid d) :
    old r w f (u+x) = old r (rollTape u w) (rollFlow u f) x := by
  simp only [old,target_shift r w f u x,add_sub_add_left_eq_sub]
  rw [shifted_rel u (target r (rollTape u w) (rollFlow u f) x)
    (regroup_shift r w f u (target r (rollTape u w) (rollFlow u f) x))]

#print axioms rollTape
#print axioms rollFlow
#print axioms image_shift
#print axioms shifted_rel
#print axioms cell_shift
#print axioms nbr_shift
#print axioms amount_shift
#print axioms dispatch_shift
#print axioms sent_shift
#print axioms regroup_shift
#print axioms claims_shift
#print axioms target_shift
#print axioms old_shift
end Paper1.Boxes.Balance
end
