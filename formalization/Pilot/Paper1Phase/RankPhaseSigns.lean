import Pilot.Paper1Phase.RankPhaseMarginal
import Pilot.Paper1Phase.RankPhaseMass

/-! The lifted kernel is strictly positive on the replicated axis and
strictly negative on every transverse unit displacement. -/
open Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Boxes.OldGroups Finset
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 850000
variable {d m : ℕ} {φ : ℝ} {D : Grid d → ℝ} {i j : Fin d}

theorem strict_axial_margin (hji : j ≠ i) (h : FinitaryCovariance φ D)
    (hn : ∀ x, x ≠ 0 → D x ≤ 0) (ha : ∀ k : Fin d, D (axis d k.val) < 0) :
    0 < D 0 + D (axis d i.val) := by
  let A := insert (0:Grid d) h.1.toFinset
  let u := axis d i.val
  let w := axis d j.val
  have hs (x) (hx : x ∉ A) : D x = 0 := by
    by_contra he
    exact hx (mem_insert_of_mem (h.1.mem_toFinset.mpr he))
  have h0 : 0 ∈ A := mem_insert_self _ _
  have hu : u ≠ 0 := fun he => by simpa [u,axis_eval] using congrFun he i
  have hw : w ≠ 0 := fun he => by simpa [w,axis_eval] using congrFun he j
  have hwu : w ≠ u := fun he => by simpa [w,u,axis_eval,hji] using congrFun he j
  have hue : u ∈ A.erase 0 := mem_erase.mpr ⟨hu,mem_insert_of_mem (h.1.mem_toFinset.mpr (ha i).ne)⟩
  have hwe : w ∈ (A.erase 0).erase u := mem_erase.mpr ⟨hwu,mem_erase.mpr
    ⟨hw,mem_insert_of_mem (h.1.mem_toFinset.mpr (ha j).ne)⟩⟩
  have hlt : (∑ x ∈ (A.erase 0).erase u, D x) < 0 :=
    sum_neg' (fun x hx => hn x (mem_erase.mp (mem_erase.mp hx).2).1) ⟨w,hwe,ha j⟩
  have hz := h.2.2.1
  rw [tsum_eq_sum hs,← sum_erase_add _ _ h0,← sum_erase_add _ _ hue] at hz
  change 0 < D 0 + D u
  linarith

theorem transverse (hji : j ≠ i) (hm : 0 < m) (D : Grid d → ℝ) :
    liftKernel i m D (axis d j.val) = D (axis d j.val) := by
  have hM : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he (a : Fin m) : coarse i a (axis d j.val) = axis d j.val := by
    funext k
    by_cases e : k = i
    · subst k
      simp [coarse,axis_eval,Ne.symm hji,Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (a.val:ℤ))
        (by omega : (a.val:ℤ) < m)]
    · simp [coarse,e]
  simp only [liftKernel,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hM]

theorem axial_neighbor (i : Fin d) (hm : 0 < m) (D : Grid d → ℝ) :
    liftKernel i m D (axis d i.val) = (m:ℝ)⁻¹ * (((m:ℝ)-1)*D 0 + D (axis d i.val)) := by
  let last : Fin m := ⟨m-1,by omega⟩
  have hM : (0:ℤ) < m := by omega
  have he : coarse i last (axis d i.val) = axis d i.val := by
    funext k
    by_cases e : k = i
    · subst k
      simp [coarse,axis_eval,show 1 + (last.val:ℤ) = (m:ℤ) by change 1 + ((m-1:ℕ):ℤ) = (m:ℤ); omega,
        Int.ediv_self hM.ne']
    · simp [coarse,e]
  have ho (a : Fin m) (ha : a ≠ last) : coarse i a (axis d i.val) = 0 := by
    have he' : a.val ≠ m-1 := fun h => ha (Fin.ext h)
    funext k
    by_cases e : k = i
    · subst k
      simp only [coarse,if_true,axis_eval,Pi.zero_apply]
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    · simp [coarse,e,axis_eval]
  rw [liftKernel,← sum_erase_add _ _ (mem_univ last),he]
  have he' : (∑ a ∈ univ.erase last, D (coarse i a (axis d i.val))) =
      ∑ _a ∈ univ.erase last, D 0 :=
    sum_congr rfl fun a ha => congrArg D (ho a (mem_erase.mp ha).1)
  rw [he',sum_const,card_erase_of_mem (mem_univ last),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hm,Nat.cast_one]

theorem lifted_signs (hji : j ≠ i) (hm : 2 ≤ m) (hp : 0 < φ) (hq : φ < 1)
    (h : FinitaryCovariance φ D) (hn : ∀ x, x ≠ 0 → D x ≤ 0)
    (ha : ∀ k : Fin d, D (axis d k.val) < 0) :
    let C := liftKernel i m D
    0 < C (axis d i.val) ∧ C (axis d j.val) < 0 ∧ AddSubgroup.closure (steps C) = ⊤ := by
  intro C
  have hM : 0 < m := by omega
  have h0 : 0 < D 0 := (kernel_origin h).symm ▸ mul_pos hp (sub_pos.mpr hq)
  have hpos : 0 < C (axis d i.val) := by
    rw [show C = liftKernel i m D from rfl,axial_neighbor i hM]
    have hl : (2:ℝ) ≤ m := by exact_mod_cast hm
    exact mul_pos (by positivity) (by nlinarith [strict_axial_margin hji h hn ha])
  have hneg (k : Fin d) (hk : k ≠ i) : C (axis d k.val) < 0 := by
    unfold C; rw [transverse hk hM]; exact ha k
  refine ⟨hpos,hneg j hji,span_axes ?_⟩
  intro k
  apply AddSubgroup.subset_closure
  refine ⟨fun he => by simpa [axis_eval] using congrFun he k,?_⟩
  by_cases hk : k = i
  · subst k; exact hpos.ne'
  · exact (hneg k hk).ne

#print axioms strict_axial_margin
#print axioms transverse
#print axioms axial_neighbor
#print axioms lifted_signs
end Paper1.RankPhase
end
