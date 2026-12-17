import Pilot.Paper1Phase.RankPhaseCounts
import Pilot.Paper1Phase.RankPhaseVariance

/-! The totals of a nonconstant linear form over the rectangular blocks
cannot all be equal. The two witnesses are based at zero and m times a
coordinate vector on which the form is nonzero. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes Paper1.Closure.Spectral
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 900000
variable {d m n : ℕ}

def project (v : Fin d → ℝ) (x : Site d n) : ℝ := ∑ j, ((x j).val:ℝ) * v j

theorem project_sub (v : Fin d → ℝ) (x y : Site d n) :
    dot (diff x y) v = project v y - project v x := by
  simp only [dot,diff,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,project]

theorem block_total (i : Fin d) (hm : 0 < m) (hn : m ∣ n) (v : Fin d → ℝ)
    (x : Site d n) (hx : (x i).val % m = 0) :
    total (label i m) (project v) (label i m x) =
      (m:ℝ) * project v x + ∑ a : Fin m, (a.val:ℝ) * v i := by
  let e := splitSite i hm hn
  let u := label i m x
  let zero : Fin m := ⟨0,hm⟩
  have h0 : e.symm (u,zero) = x := by
    apply e.symm_apply_eq.mpr
    exact Prod.ext rfl (Fin.ext hx.symm)
  have hl (y : Label i m n) (a : Fin m) : label i m (e.symm (y,a)) = y :=
    congrArg Prod.fst (e.apply_symm_apply (y,a))
  have he (a : Fin m) : project v (e.symm (u,a)) = project v x + (a.val:ℝ)*v i := by
    have hs : diff (e.symm (u,zero)) (e.symm (u,a)) =
        (fun j => if j = i then (a.val:ℤ) else 0) := by
      apply (same_diff hm hn i u zero a _).mpr
      exact ⟨fun j hj => if_neg hj,by simp [zero]⟩
    rw [h0] at hs
    have h := project_sub v x (e.symm (u,a))
    rw [hs] at h
    simp [dot] at h
    linarith
  unfold total
  rw [sum_filter,← e.symm.sum_comp (fun y => if label i m y = label i m x then project v y else 0),
    Fintype.sum_prod_type,sum_eq_single u]
  · simp only [hl,show label i m x = u from rfl,if_true,he,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
  · intro y _ hy
    apply sum_eq_zero
    intro a _
    rw [hl,if_neg hy]
  · simp

theorem different_totals (i : Fin d) (hm : 0 < m) (hn : m ∣ n) (hs : m < n)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    ∃ u w : Label i m n, total (label i m) (project v : Site d n → ℝ) u ≠
      total (label i m) (project v) w := by
  obtain ⟨j,hj⟩ := direction_index hv
  let x : Site d n := fun _ => ⟨0,by omega⟩
  let y : Site d n := fun k => if k = j then ⟨m,hs⟩ else x k
  have hy : (y i).val % m = 0 := by by_cases hi : i = j <;> simp [y,x,hi]
  have hp : project v y = (m:ℝ) * v j := by
    unfold project
    rw [sum_eq_single j]
    · simp [y]
    · intro k _ hk; simp [y,hk,x]
    · simp
  refine ⟨label i m y,label i m x,?_⟩
  rw [block_total i hm hn v y hy,block_total i hm hn v x (by simp [x]),hp,
    show project v x = 0 by simp [project,x],mul_zero,ne_eq,add_left_inj]
  exact mul_ne_zero (by positivity) (mul_ne_zero (by positivity) hj)

theorem box_strict (i : Fin d) (hm : 0 < m) (hn : m ∣ n) (hs : m < n)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    Fintype.card (Label i m n) * (∑ x : Site d n, ∑ y : Site d n, if label i m x = label i m y
      then (dot (diff x y) v)^2 else 0) <
    ∑ x : Site d n, ∑ y : Site d n, (dot (diff x y) v)^2 := by
  simp only [project_sub]
  exact between_pos (label i m) (project v) (fiber_count i hm hn)
    (by rw [split_card i hm hn]; simp [Site,Fintype.card_fun]) (different_totals i hm hn hs hv)

#print axioms project_sub
#print axioms block_total
#print axioms different_totals
#print axioms box_strict
end Paper1.RankPhase
end
