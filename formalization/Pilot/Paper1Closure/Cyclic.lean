import Pilot.Paper1Closure.WindowPairs
import Mathlib.Algebra.Group.Fin.Basic

/-! Displacement of an ordered pair after one common uniform cyclic shift. -/
open Paper1.Boxes Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} [NeZero n]

theorem cyclic_congruent {x y a b : Site d n} (h : diff a b = diff x y) : b - a = y - x := by
  apply sub_eq_sub_iff_add_eq_add.mpr
  funext i
  have hi := congrFun h i
  change ((b i).val:ℤ) - (a i).val = ((y i).val:ℤ) - (x i).val at hi
  have he : (b i).val + (x i).val = (y i).val + (a i).val := by omega
  exact Fin.ext (congrArg (fun l : ℕ => l % n) he)

def shiftedWeight (x y : Site d n) (h : Grid d) : ℝ :=
  (∑ t : Site d n, if diff (x+t) (y+t) = h then (1:ℝ) else 0) / (n:ℝ)^d

omit [NeZero n] in
theorem shifted_nonneg (x y : Site d n) (h : Grid d) : 0 ≤ shiftedWeight x y h := by
  unfold shiftedWeight
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

omit [NeZero n] in
theorem shifted_out (x y : Site d n) {h : Grid d} (ho : h ∉ offsets d n) :
    shiftedWeight x y h = 0 := by
  have he (t : Site d n) : diff (x+t) (y+t) ≠ h :=
    fun e => ho ((mem_offsets h).mpr ⟨_,_,e⟩)
  simp [shiftedWeight,he]

theorem shifted_mass (x y : Site d n) :
    ∑ h ∈ offsets d n, shiftedWeight x y h = 1 := by
  have hm (t : Site d n) : diff (x+t) (y+t) ∈ offsets d n :=
    (mem_offsets _).mpr ⟨_,_,rfl⟩
  unfold shiftedWeight
  rw [← sum_div,sum_comm]
  simp only [sum_ite_eq,if_pos (hm _),sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [show Fintype.card (Site d n) = n^d by simp [Site,Fintype.card_fun],Nat.cast_pow]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact div_self (by positivity)

theorem shifted_card (x y : Site d n) :
    (univ.filter fun t : Site d n => diff (x+t) (y+t) = diff x y).card =
      (pairsAt n (diff x y)).card := by
  refine card_bij (fun t _ => (x+t,y+t)) ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  · intro s _ t _ h
    exact add_left_cancel (congrArg Prod.fst h)
  · rintro ⟨a,b⟩ hab
    have hh : diff a b = diff x y := (mem_filter.mp hab).2
    have h1 : x + (a-x) = a := by abel
    have h2 : y + (a-x) = b := by
      calc
        _ = (y-x)+a := by abel
        _ = b := by rw [← cyclic_congruent hh,sub_add_cancel]
    exact ⟨a-x,mem_filter.mpr ⟨mem_univ _,by rw [h1,h2,hh]⟩,Prod.ext h1 h2⟩

theorem shifted_retained (x y : Site d n) :
    shiftedWeight x y (diff x y) = window n (diff x y) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [shiftedWeight,← sum_filter,sum_const,nsmul_eq_mul,mul_one,shifted_card,
    ordered_pair_card hn,mul_div_cancel_left₀ _ (by positivity)]

theorem shifted_cost (x y : Site d n) (a : ℝ) :
    (∑ h ∈ offsets d n, |shiftedWeight x y h * a - (if diff x y = h then a else 0)|) =
      2 * (1 - window n (diff x y)) * |a| := by
  have h0 := (window_bounds n (diff x y)).2
  have he (h : Grid d) : |shiftedWeight x y h * a - (if diff x y = h then a else 0)| =
      shiftedWeight x y h * |a| +
        (if diff x y = h then (1-2*window n (diff x y))*|a| else 0) := by
    by_cases h1 : diff x y = h
    · subst h
      rw [if_pos rfl,if_pos rfl,shifted_retained,abs_sub_comm,
        show a - window n (diff x y) * a = (1-window n (diff x y))*a by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr h0)]
      ring
    · rw [if_neg h1,if_neg h1,sub_zero,abs_mul,abs_of_nonneg (shifted_nonneg _ _ _),add_zero]
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,shifted_mass,sum_ite_eq,if_pos ((mem_offsets _).mpr ⟨x,y,rfl⟩)]
  ring

#print axioms cyclic_congruent
#print axioms shiftedWeight
#print axioms shifted_nonneg
#print axioms shifted_out
#print axioms shifted_mass
#print axioms shifted_card
#print axioms shifted_retained
#print axioms shifted_cost
end Paper1.Closure
end
