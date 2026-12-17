import Pilot.Paper2Full.SaturationViews

/-! Compact parameters for all unlabelled copies. Integer shifts are removed by
reducing the inverse lattice coordinates to the closed unit cube. -/
open Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 1700000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ}

def rotations (d : ℕ) := {Q : Matrix (Fin d) (Fin d) ℝ | Qᵀ * Q = 1}

def params (d : ℕ) := rotations d ×ˢ Icc (0 : Fin d → ℝ) 1

def orbitAt (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ)
    (z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :=
  copySet V z.1 ((z.1 * basis V) *ᵥ z.2)

theorem rotations_compact (d : ℕ) : IsCompact (rotations d) := by
  have hc : IsClosed (rotations d) := isClosed_eq
    (show Continuous (fun Q : Matrix (Fin d) (Fin d) ℝ => Qᵀ * Q) from
      continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  let K := Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hk.of_isClosed_subset hc ?_
  refine fun (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) => ?_
  intro i _ j _
  have he : ∑ k, Q k j * Q k j = 1 := by
    simpa only [mul_apply,transpose_apply,one_apply_eq] using
      congrArg (fun R : Matrix (Fin d) (Fin d) ℝ => R j j) (show Qᵀ * Q = 1 from hQ)
  have h : Q i j * Q i j ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun k => Q k j * Q k j)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)) he.le
  exact ⟨by nlinarith,by nlinarith⟩

theorem params_compact (d : ℕ) : IsCompact (params d) :=
  (rotations_compact d).prod isCompact_Icc

theorem reduce_copy (hv : generic V) (hq : Qᵀ * Q = 1) (b : Fin d → ℝ) :
    ∃ u ∈ Icc (0 : Fin d → ℝ) 1, copySet V Q b = orbitAt V (Q,u) := by
  let A := Q * basis V
  have ha : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    apply abs_pos.mp
    rw [show |A.det| = |(basis V).det| from rotated_det hq _]
    exact abs_pos.mpr (prefix_invertible V hv).ne_zero
  let y := A⁻¹ *ᵥ b
  let z := fun i => ⌊y i⌋
  let u := fun i => Int.fract (y i)
  refine ⟨u,⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩,?_⟩
  have hy : (fun i => (z i : ℝ)) + u = y := by
    funext i
    exact Int.floor_add_fract _
  have hb : A *ᵥ (fun i => (z i : ℝ)) + A *ᵥ u = b := by
    rw [← mulVec_add,hy]
    unfold y
    rw [mulVec_mulVec,mul_nonsing_inv _ ha,one_mulVec]
  exact (congrArg (copySet V Q) hb).symm.trans (copy_period V Q _ z)

theorem orbit_image (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ)
    (z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :
    orbitAt V z = Set.range (fun a => z.1 *ᵥ point V z.2 a) := by
  rw [show (fun a => z.1 *ᵥ point V z.2 a) = (z.1 *ᵥ ·) ∘ point V z.2 from rfl,
    Set.range_comp,point_image,Set.image_image]
  unfold orbitAt copySet
  apply Set.image_congr
  intro y _
  simp only [mulVec_add,mulVec_mulVec]

theorem orbit_finite_labels (hv : generic V) {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    ∃ s : Finset (Fin m × (Fin d → ℤ)), ∀ z ∈ params d, ∀ a,
      z.1 *ᵥ point V z.2 a ∈ K → a ∈ s := by
  let f := fun z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => z.1ᵀ *ᵥ z.2
  have hc : Continuous f := continuous_fst.matrix_transpose.matrix_mulVec continuous_snd
  obtain ⟨s,hs⟩ := finite_window (V := V) (prefix_invertible V hv)
    (((rotations_compact d).prod hK).image hc)
  refine ⟨s,?_⟩
  rintro ⟨Q,u⟩ ⟨hq,hu⟩ a ha
  apply hs.self_of_nhds u hu a
  refine ⟨(Q,Q *ᵥ point V u a),⟨hq,ha⟩,?_⟩
  change Qᵀ *ᵥ (Q *ᵥ point V u a) = _
  rw [mulVec_mulVec,show Qᵀ * Q = 1 from hq,one_mulVec]

#print axioms rotations_compact
#print axioms params_compact
#print axioms reduce_copy
#print axioms orbit_image
#print axioms orbit_finite_labels
end Paper2.Saturation
end
