import Pilot.Paper1Full.RiskSummability

/-! A cubical version of the quartet mesh. The error is measured in the
sup norm and each finite mesh has an explicit number of lattice points. -/
open Finset Paper1Full.Resampling Paper1Full.RiskSummability
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ}

def near (e h y : Grid d) : Prop := ‖h - (y+y+e)‖ ≤ ‖h‖ / 1000

def mesh (c : Grid d) (u : ℝ) := (box d ⌊u⌋₊).image (fun i => c+i)

theorem mesh_card (c : Grid d) (u : ℝ) :
    ((mesh c u).card : ℝ) = (2 * (⌊u⌋₊ : ℝ) + 1)^d := by
  rw [mesh,card_image_of_injective _ (add_right_injective c),box_card]
  push_cast
  rfl

theorem in_mesh (c x : Grid d) {u : ℝ} (hu : 0 ≤ u) : x ∈ mesh c u ↔ ‖x-c‖ ≤ u := by
  rw [mesh,mem_image,pi_norm_le_iff_of_nonneg hu]
  constructor
  · rintro ⟨a,ha,rfl⟩ i
    rw [add_sub_cancel_left,Int.norm_eq_abs]
    apply le_trans _ (Nat.floor_le hu)
    rw [abs_le]
    exact_mod_cast (box_mem a).mp ha i
  · intro hh
    refine ⟨x-c,(box_mem _).mpr (fun i => ?_),add_sub_cancel _ _⟩
    have hi := hh i
    rw [Int.norm_eq_abs] at hi
    have h : ((x-c) i).natAbs ≤ ⌊u⌋₊ := Nat.le_floor (by
      have he : (((x-c) i).natAbs : ℝ) = |((x-c) i : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact he.trans_le hi)
    omega

theorem twice (a : Grid d) : ‖a+a‖ = 2 * ‖a‖ := by
  refine le_antisymm ((norm_add_le _ _).trans_eq (two_mul _).symm) ?_
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2),pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := norm_le_pi_norm (a+a) i
  rw [Pi.add_apply,Int.norm_eq_abs,Int.cast_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [Int.norm_eq_abs]
  linarith

theorem midpoint (a : Grid d) : ∃ b : Grid d, ‖a-(b+b)‖ ≤ 1 := by
  refine ⟨fun i => a i / 2,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
  rw [Int.norm_eq_abs,abs_le]
  simp only [Pi.sub_apply,Pi.add_apply]
  constructor <;> norm_cast <;> omega

theorem lower_mesh (e h : Grid d) (hr : 200000 ≤ ‖h‖) :
    ∃ S : Finset (Grid d), (∀ y ∈ S, near e h y) ∧ (0.00099 * ‖h‖)^d ≤ (S.card:ℝ) := by
  obtain ⟨b,hb⟩ := midpoint (h-e)
  let u := (‖h‖/1000 - 1)/2
  refine ⟨mesh b u,?_,?_⟩
  · intro y hy
    have h1 := (in_mesh b y (show 0 ≤ u by unfold u;linarith)).mp hy
    have he : h-(y+y+e) = (h-e-(b+b)) - ((y-b)+(y-b)) := by abel
    unfold near
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [twice]
    unfold u at h1
    linarith
  · rw [mesh_card]
    apply pow_le_pow_left₀ (by positivity)
    have hf := Nat.lt_floor_add_one u
    unfold u at hf
    linarith

theorem incoming (h z a : Grid d) (hr : 200000 ≤ ‖z‖) (ha : ‖a‖ ≤ 1)
    (hh : ‖h-(z+z+a)‖ ≤ ‖h‖/1000) :
    1.99*‖z‖ ≤ ‖h‖ ∧ h ∈ mesh (z+z+a) (0.00201*‖z‖) := by
  have h1 := norm_sub_norm_le h (z+z+a)
  have h2 := norm_sub_norm_le (z+z+a) h
  rw [norm_sub_rev] at h2
  have h3 := norm_add_le (z+z) a
  have h4 := norm_sub_le (z+z+a) a
  rw [add_sub_cancel_right,twice] at h4
  rw [twice] at h3
  rw [in_mesh _ _ (by positivity)]
  constructor <;> linarith

theorem upper_mesh (c z : Grid d) (hr : 200000 ≤ ‖z‖) :
    ((mesh c (0.00201*‖z‖)).card : ℝ) ≤ (0.0041*‖z‖)^d := by
  rw [mesh_card]
  apply pow_le_pow_left₀ (by positivity)
  linarith [Nat.floor_le (show 0 ≤ 0.00201*‖z‖ by positivity)]

#print axioms mesh_card
#print axioms in_mesh
#print axioms twice
#print axioms midpoint
#print axioms lower_mesh
#print axioms incoming
#print axioms upper_mesh
end Paper1Tail.QuartetMesh
end
