import Pilot.Paper1Tail.QuartetMass

/-! All starts in a positive-weight request are separated. The whole
request lies in one ball of radius twice its dyadic scale. -/
open Finset Paper1Full.Resampling Paper1Full.RiskSummability
noncomputable section
namespace Paper1Tail.QuartetMesh
variable {d : ℕ} {A L : ℝ} {e h y : Grid d}

theorem middle_bounds (he : ‖e‖ ≤ 1) (hh : 200000 ≤ ‖h‖) (hy : near e h y) :
    6 < ‖y‖ ∧ ‖y‖ ≤ ‖h‖ ∧ 6 < ‖h-y‖ ∧ ‖h-y‖ ≤ ‖h‖ := by
  have h1 := norm_sub_norm_le h (y+y+e)
  have h2 := norm_sub_norm_le (y+y+e) h
  rw [norm_sub_rev] at h2
  have h3 := norm_add_le (y+y) e
  have h4 := norm_sub_le (y+y+e) e
  rw [add_sub_cancel_right,twice] at h4
  rw [twice] at h3
  have h5 := norm_sub_norm_le h y
  have h6 := norm_add_le (h-(y+y+e)) (y+e)
  rw [show h-(y+y+e)+(y+e) = h-y by abel] at h6
  unfold near at hy
  have h7 := norm_add_le y e
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem far_from_box {z : Grid d} (hz : 6 < ‖z‖) : z ∉ box d 6 := by
  intro h
  refine (not_le.mpr hz) ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 6)).mpr fun i => ?_)
  rw [Int.norm_eq_abs,abs_le]
  exact_mod_cast (box_mem _).mp h i

theorem weight_scale (hl : 200000 ≤ L) (he : ‖e‖ ≤ 1) (hw : weight A L e h y ≠ 0) :
    ∃ j : ℕ, let s := L*2^j
             s ≤ ‖h‖ ∧ ‖h‖ < 2*s ∧ 6 < ‖h‖ ∧ 6 < ‖y‖ ∧ ‖y‖ < 2*s ∧ 6 < ‖h-y‖ := by
  have hp : L ≤ ‖h‖ ∧ near e h y := by
    by_contra hc
    simp [weight,hc] at hw
  obtain ⟨j,hj⟩ := shell_cover (by linarith : 1 ≤ L) hp.1
  obtain ⟨ha,hb⟩ := (shell_mem (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ L)
    (one_le_pow₀ (by norm_num))) h).mp hj
  obtain ⟨h1,h2,h3,_⟩ := middle_bounds he (hl.trans hp.1) hp.2
  exact ⟨j,ha,hb,by linarith [hp.1],h1,h2.trans_lt hb,h3⟩

theorem exclusion_card {s : ℝ} (hs : 1 ≤ s) (x : Grid d) :
    ((mesh x (6*s)).card:ℝ) ≤ (13*s)^d := by
  rw [mesh_card]
  apply pow_le_pow_left₀ (by positivity)
  linarith [Nat.floor_le (show 0 ≤ 6*s by linarith)]

#print axioms middle_bounds
#print axioms far_from_box
#print axioms weight_scale
#print axioms exclusion_card
end Paper1Tail.QuartetMesh
end
