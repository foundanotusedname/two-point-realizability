import Pilot.Paper1Phase.RankPhaseSegment
import Pilot.Paper1Phase.RankPhaseAddress

/-! Count within-block ordered pairs, retaining the displacement and the
normalization of the full cube rather than conditioning on a row. -/
open Finset Paper1Full.Resampling Paper1.Closure Paper1.Boxes
open scoped Classical
noncomputable section
namespace Paper1.RankPhase
set_option maxHeartbeats 1200000
variable {d n m : ℕ} {i : Fin d}

theorem box_count (hn : 0 < n) (h : Grid d) :
    (∑ x : Site d n, ∑ y : Site d n, if diff x y = h then (1:ℝ) else 0) =
      (n:ℝ)^d * window n h := by
  rw [← Fintype.sum_prod_type (fun p : Site d n × Site d n =>
      if diff p.1 p.2 = h then (1:ℝ) else 0),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact ordered_pair_card hn h

theorem digit_count (hm : 0 < m) (z : ℤ) :
    (∑ a : Fin m, ∑ b : Fin m, if (b.val:ℤ)-a.val = z then (1:ℝ) else 0) =
      m * sideWeight m z := by
  let e : Fin m ≃ Site 1 m := {
    toFun := fun a _ => a
    invFun := fun x => x 0
    left_inv := fun _ => rfl
    right_inv := fun x => funext fun j => congrArg x (Subsingleton.elim 0 j) }
  have he (a b : Fin m) : diff (e a) (e b) = (fun _ => z) ↔ (b.val:ℤ)-a.val = z :=
    ⟨fun h => congrFun h 0,fun h => funext fun _ => h⟩
  have hh := box_count (d:=1) hm (fun _ => z)
  rw [pow_one,window,Fintype.prod_unique] at hh
  refine Eq.trans ?_ hh
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.sum_equiv e
  intro b
  simp only [he]

theorem same_diff (hm : 0 < m) (hn : m ∣ n) (i : Fin d) (u : Label i m n)
    (a b : Fin m) (h : Grid d) :
    diff ((splitSite i hm hn).symm (u,a)) ((splitSite i hm hn).symm (u,b)) = h ↔
      axial i h ∧ (b.val:ℤ)-a.val = h i := by
  let e := splitSite i hm hn
  let x := e.symm (u,a)
  let y := e.symm (u,b)
  have hx : (label i m x,digit i hm x) = (u,a) := e.apply_symm_apply _
  have hy : (label i m y,digit i hm y) = (u,b) := e.apply_symm_apply _
  obtain ⟨he,hh⟩ := label_eq.mp (show label i m x = label i m y from
    (congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)
  have ha : (x i).val % m = a.val := congrArg (fun p => p.2.val) hx
  have hb : (y i).val % m = b.val := congrArg (fun p => p.2.val) hy
  have hd : diff x y i = (b.val:ℤ)-a.val := by
    have hx' := Nat.mod_add_div (x i).val m
    have hy' := Nat.mod_add_div (y i).val m
    rw [ha,he] at hx'
    rw [hb] at hy'
    unfold diff
    omega
  have ho (j) (hj : j ≠ i) : diff x y j = 0 := by simp [diff,hh j hj]
  change diff x y = h ↔ _
  constructor
  · rintro rfl
    exact ⟨ho,hd.symm⟩
  · rintro ⟨hz,hi⟩
    funext j
    by_cases e' : j = i
    · subst j; exact hd.trans hi
    · exact (ho j e').trans (hz j e').symm

theorem block_count (hm : 0 < m) (hn : m ∣ n) (i : Fin d) (h : Grid d) :
    (∑ x : Site d n, ∑ y : Site d n, if diff x y = h then
      (if label i m x = label i m y then (1:ℝ) else 0) else 0) =
      (n:ℝ)^d * block i m h := by
  let e := splitSite i hm hn
  let G := fun x y : Site d n => if diff x y = h then
    (if label i m x = label i m y then (1:ℝ) else 0) else 0
  have hx (u : Label i m n) (a : Fin m) : label i m (e.symm (u,a)) = u :=
    congrArg Prod.fst (e.apply_symm_apply (u,a))
  have step (u : Label i m n) (a : Fin m) :
      (∑ y, G (e.symm (u,a)) y) =
        ∑ b : Fin m, if axial i h ∧ (b.val:ℤ)-a.val = h i then (1:ℝ) else 0 := by
    rw [← e.symm.sum_comp (G (e.symm (u,a))),Fintype.sum_prod_type,sum_eq_single u]
    · apply sum_congr rfl
      intro b _
      unfold G
      rw [hx,hx,if_pos rfl]
      by_cases hd : diff (e.symm (u,a)) (e.symm (u,b)) = h
      · rw [if_pos hd,if_pos ((same_diff hm hn i u a b h).mp hd)]
      · rw [if_neg hd,if_neg (mt (same_diff hm hn i u a b h).mpr hd)]
    · intro v _ hv
      apply sum_eq_zero
      intro b _
      simp [G,hx,Ne.symm hv]
    · simp
  change (∑ x, ∑ y, G x y) = _
  rw [← e.symm.sum_comp (fun x => ∑ y, G x y),Fintype.sum_prod_type]
  simp_rw [step]
  rw [sum_const,card_univ,nsmul_eq_mul]
  by_cases ha : axial i h
  · simp only [ha,true_and,digit_count hm,block,if_true]
    have hc : (Fintype.card (Label i m n):ℝ) * m = (n:ℝ)^d := by
      exact_mod_cast split_card i hm hn
    rw [← mul_assoc,hc]
  · simp [block,ha]

#print axioms box_count
#print axioms digit_count
#print axioms same_diff
#print axioms block_count
end Paper1.RankPhase
end
