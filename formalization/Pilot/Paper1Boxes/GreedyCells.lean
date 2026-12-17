import Pilot.Paper1Boxes.GreedyLaw

/-! Use the nearest center in the first two coordinates. Ties only depend on
relative displacement. A half-square belongs to its own center. -/
open MeasureTheory Finset Paper1Full.Resampling
open scoped Classical
noncomputable section
namespace Paper1.Boxes.Greedy
set_option maxHeartbeats 1100000
variable {d r : ℕ}

def square (d r : ℕ) := (box d r).filter fun z => ∀ i : Fin d, 2 ≤ i.val → z i = 0

theorem square_mem (x : Grid d) : x ∈ square d r ↔
    (∀ i, -(r:ℤ) ≤ x i ∧ x i ≤ r) ∧ (∀ i : Fin d, 2 ≤ i.val → x i = 0) := by
  rw [square,mem_filter,box_mem]

theorem square_zero (d r : ℕ) : 0 ∈ square d r := by simp [square_mem]

theorem square_neg {x : Grid d} (h : x ∈ square d r) : -x ∈ square d r := by
  rw [square_mem] at h ⊢
  constructor
  · intro i
    have := h.1 i
    simp only [Pi.neg_apply]
    omega
  · intro i hi
    simp [h.2 i hi]

def distance (z : Grid d) := univ.sup fun i => (z i).natAbs

theorem dist_le (z : Grid d) : distance z ≤ r ↔ ∀ i, -(r:ℤ) ≤ z i ∧ z i ≤ r := by
  rw [distance, Finset.sup_le_iff]
  simp only [mem_univ,true_implies]
  exact forall_congr' fun i => by omega

def nearest (A : Finset (Grid d)) : Grid d :=
  if h : A.Nonempty then (exists_min_image A distance h).choose else 0

theorem nearest_spec {A : Finset (Grid d)} (h : A.Nonempty) :
    nearest A ∈ A ∧ ∀ z ∈ A, distance (nearest A) ≤ distance z := by
  rw [nearest,dif_pos h]
  exact (exists_min_image A distance h).choose_spec

def options (r : ℕ) (w : Tape d) (x : Grid d) :=
  (square d r).filter fun z => centers (square d r) w (x+z)

def owner (r : ℕ) (w : Tape d) (x : Grid d) := x + nearest (options r w x)

theorem owner_shift (r : ℕ) (w : Tape d) (u x : Grid d) :
    u + owner r (fun z => w (u+z)) x = owner r w (u+x) := by
  simp only [owner,options,stationary,add_assoc]

theorem owner_member {w : Tape d} {x : Grid d} (h : (options r w x).Nonempty) :
    centers (square d r) w (owner r w x) ∧ owner r w x - x ∈ square d r := by
  obtain ⟨ha,hc⟩ := mem_filter.mp (nearest_spec h).1
  exact ⟨hc,by simpa [owner] using ha⟩

theorem owns_inner {w : Tape d} {x b : Grid d} (hc : centers (square d r) w b)
    (hx : x-b ∈ square d (r/2)) : owner r w x = b := by
  have hnear : b-x ∈ square d (r/2) := by simpa using square_neg hx
  have hsub : b-x ∈ square d r := by
    rw [square_mem] at hnear ⊢
    refine ⟨?_,hnear.2⟩
    intro i
    have := hnear.1 i
    omega
  have hb : b-x ∈ options r w x := mem_filter.mpr ⟨hsub,by simpa using hc⟩
  have hh : (options r w x).Nonempty := ⟨_,hb⟩
  have hd := (nearest_spec hh).2 _ hb
  have hl : distance (owner r w x - x) ≤ r/2 := by
    simpa [owner] using hd.trans ((dist_le _).mpr ((square_mem _).mp hnear).1)
  obtain ⟨hown,hs⟩ := owner_member hh
  apply separated (fun _ => square_neg) w hown hc
  rw [square_mem] at hs hnear ⊢
  constructor
  · intro i
    have h1 := (dist_le _).mp hl i
    have h2 := hnear.1 i
    simp only [Pi.sub_apply] at h1 h2 ⊢
    omega
  · intro i hi
    have h1 := hs.2 i hi
    have h2 := hnear.2 i hi
    simp only [Pi.sub_apply] at h1 h2 ⊢
    omega

theorem owner_local (r : ℕ) : ∀ᵐ w ∂tapeLaw d, ∀ x, ∃ s : Finset (Grid d),
    ∀ w' : Tape d, (∀ y ∈ s, w y = w' y) → owner r w x = owner r w' x := by
  filter_upwards [maximal_finitary (square_zero d r) (fun _ => square_neg)] with w hw
  choose s hs using hw.2.2
  intro x
  refine ⟨(square d r).biUnion fun z => s (x+z),?_⟩
  intro w' h
  have he : options r w x = options r w' x := by
    apply filter_congr
    intro z hz
    exact hs (x+z) w' (fun y hy => h y (mem_biUnion.mpr ⟨z,hz,hy⟩))
  rw [owner,owner,he]

theorem owner_meas (r : ℕ) (x : Grid d) : Measurable (fun w : Tape d => owner r w x) := by
  let I := square d r
  let obs (w : Tape d) (z : I) := decide (centers I w (x+z.val))
  have hm : Measurable obs := by
    apply measurable_pi_lambda
    intro z
    have he : (fun w : Tape d => obs w z) = fun w => if centers I w (x+z.val) then true else false := by
      funext w
      unfold obs
      split <;> simp_all
    rw [he]
    exact Measurable.ite (centers_meas I (x+z.val)) measurable_const measurable_const
  let F (t : I → Bool) := x + nearest ((I.attach.filter fun z => t z = true).image Subtype.val)
  have he : (fun w : Tape d => owner r w x) = F ∘ obs := by
    funext w
    apply congrArg (x + ·)
    apply congrArg nearest
    ext z
    simp [options,F,obs,I,and_comm]
  rw [he]
  exact (measurable_of_countable F).comp hm

#print axioms square
#print axioms square_mem
#print axioms square_zero
#print axioms square_neg
#print axioms distance
#print axioms dist_le
#print axioms nearest
#print axioms nearest_spec
#print axioms options
#print axioms owner
#print axioms owner_shift
#print axioms owner_member
#print axioms owns_inner
#print axioms owner_local
#print axioms owner_meas
end Paper1.Boxes.Greedy
end
