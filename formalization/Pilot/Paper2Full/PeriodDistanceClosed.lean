import Pilot.Paper2Full.RadialTemplate

/-! The distance table meets every bounded interval in a finite set. -/
open Set Metric Matrix
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2400000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

theorem distance_table_finite (hv : generic V) {R : ℝ} (hr : 1 ≤ R) :
    (DistSet V ∩ Iic R).Finite := by
  classical
  obtain ⟨C,hC,H⟩ := prefix_control hv
  let S := intGrid (C*R+1)
  have hr0 : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hf : {t | Allowed t ∧ sizeSq (pt V t) ≤ R^2}.Finite := by
    apply (Fintype.piFinset (fun _ : Fin d ⊕ Fin m => S)).finite_toSet.subset
    rintro t ⟨ht,h⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hbound : |(t i:ℝ)| ≤ C*R+1 := by
      cases i with
      | inl i =>
        have b := (norm_le_pi_norm (proj t) i).trans (H R hr t ht h)
        rw [Real.norm_eq_abs] at b
        change |proj t i| ≤ _
        linarith
      | inr i =>
        obtain ⟨a,b,hab⟩ := ht
        change |(tail t i:ℝ)| ≤ _
        rw [hab]
        apply le_trans _ (by nlinarith : (1:ℝ) ≤ C*R+1)
        rw [abs_le]
        exact_mod_cast Roots.bounds a b i
    simpa [S] using floor_mem_grid hbound
  apply (hf.image (fun t => Real.sqrt (sqLen V t))).subset
  rintro y ⟨⟨t,ht,_,rfl⟩,hy⟩
  refine ⟨t,⟨ht,?_⟩,rfl⟩
  exact (Real.sqrt_le_iff.mp (show Real.sqrt (sqLen V t) ≤ R from hy)).2

theorem distance_table_closed (hv : generic V) : IsClosed (DistSet V) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  let R := max 1 (x+1)
  have hR : x < R := lt_of_lt_of_le (lt_add_one x) (le_max_right _ _)
  have hclosed := (distance_table_finite hv (show 1 ≤ R from le_max_left _ _)).isClosed
  have hn : x ∈ (DistSet V ∩ Iic R)ᶜ := fun h => hx h.1
  filter_upwards [hclosed.isOpen_compl.mem_nhds hn,gt_mem_nhds hR] with y hy hyd
  exact fun h => hy ⟨h,le_of_lt hyd⟩

#print axioms distance_table_finite
#print axioms distance_table_closed
end Paper2.Period
