import Pilot.Paper1Tail.PlanarOpen

/-! Rotation orbit of the labelled equilateral triangle. The action is
by linear isometries preserving the signed two-dimensional determinant. -/
open Paper1Tail.Kernel Set Metric
noncomputable section
namespace Paper1Tail.Planar
abbrev Orth := Plane ≃ₗᵢ[ℝ] Plane

def Rotation (R : Orth) := ∀ x y, cross (R x) (R y) = cross x y

def turn (R : Orth) (u : Triangle) : Triangle := fun i => R (u i)

theorem rotation_inv {R : Orth} (h : Rotation R) : Rotation R.symm := by
  intro x y
  simpa using (h (R.symm x) (R.symm y)).symm

theorem rotation_area {R : Orth} (h : Rotation R) (u : Triangle) : area (turn R u) = area u := by
  simp [area,turn,h _ _]

theorem rotation_bary {R : Orth} (h : Rotation R) (u : Triangle) (i : Fin 3) :
    bary (turn R u) i = bary u i := by
  unfold bary
  rw [rotation_area h]
  simp only [turn,h _ _]

theorem rotation_good {R : Orth} (h : Rotation R) {u : Triangle} (hu : Good u) :
    Good (turn R u) := by
  unfold Good
  simp only [rotation_area h,rotation_bary h,turn,← map_sub,R.norm_map]
  exact hu

def tube (ε : ℝ) : Set Triangle := {u | ∃ R : Orth, Rotation R ∧ u ∈ ball (turn R equilateral) ε}

theorem tube_open (ε : ℝ) : IsOpen (tube ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨R,h,hu⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds hu) fun v hv => ⟨R,h,hv⟩

theorem tube_contains (ε : ℝ) : ball equilateral ε ⊆ tube ε := fun _ hu =>
  ⟨LinearIsometryEquiv.refl ℝ Plane, fun _ _ => rfl,hu⟩

theorem tube_map {ε : ℝ} (he : 0 < ε) {R : Orth} (h : Rotation R) {u : Triangle}
    (hu : u ∈ tube ε) : turn R u ∈ tube ε := by
  obtain ⟨T,ht,hu⟩ := hu
  refine ⟨T.trans R,fun x y => (h (T x) (T y)).trans (ht x y),?_⟩
  rw [mem_ball,dist_pi_lt_iff he] at hu ⊢
  exact fun i => (R.isometry.dist_eq (u i) (T (equilateral i))).trans_lt (hu i)

theorem tube_preimage {ε : ℝ} (he : 0 < ε) {R : Orth} (h : Rotation R) :
    turn R ⁻¹' tube ε = tube ε := by
  ext u
  constructor
  · intro hu
    have heq : turn R.symm (turn R u) = u := by funext i; exact R.symm_apply_apply (u i)
    simpa only [heq] using tube_map he (rotation_inv h) (u:=turn R u) hu
  · exact tube_map he h

theorem tube_good {ε : ℝ} (he : 0 < ε) (hs : closedBall equilateral ε ⊆ {u | Good u}) :
    tube ε ⊆ {u | Good u} := by
  rintro u ⟨R,hr,hu⟩
  have hm : turn R.symm u ∈ ball equilateral ε := by
    rw [mem_ball,dist_pi_lt_iff he] at hu ⊢
    intro i
    simpa [turn] using (R.symm.isometry.dist_eq (u i) (R (equilateral i))).trans_lt (hu i)
  have h := rotation_good hr (u:=turn R.symm u) (hs (ball_subset_closedBall hm))
  have heq : turn R (turn R.symm u) = u := by funext i; exact R.apply_symm_apply (u i)
  rw [heq] at h
  exact h

#print axioms rotation_inv
#print axioms rotation_area
#print axioms rotation_bary
#print axioms rotation_good
#print axioms tube_open
#print axioms tube_contains
#print axioms tube_map
#print axioms tube_preimage
#print axioms tube_good
end Paper1Tail.Planar
end
