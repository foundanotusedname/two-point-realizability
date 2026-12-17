import Pilot.Paper1Closure.WindowMass
import Pilot.Paper1Boxes.Representatives

/-! Counting the actual ordered pairs in an integer box. Each coordinate
can choose the smaller endpoint in exactly n minus the absolute offset
positions, with natural subtraction giving zero outside the box. -/
open Paper1.Boxes Paper1Full.Resampling Finset
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ}

def pairsAt (n : ℕ) (h : Grid d) :=
  (univ : Finset (Site d n × Site d n)).filter fun z => diff z.1 z.2 = h

def pairEquiv (n : ℕ) (h : Grid d) : ↥(pairsAt n h) ≃ (∀ i : Fin d, Fin (n-(h i).natAbs)) where
  toFun p i := ⟨(p.val.1 i).val-(-h i).toNat,by
    have he := congrFun (mem_filter.mp p.property).2 i
    change ((p.val.2 i).val:ℤ) - (p.val.1 i).val = h i at he
    have hx := (p.val.1 i).isLt
    have hy := (p.val.2 i).isLt
    omega⟩
  invFun t := ⟨(fun i => ⟨(t i).val+(-h i).toNat,by have := (t i).isLt; omega⟩,
    fun i => ⟨(t i).val+(h i).toNat,by have := (t i).isLt; omega⟩),by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      funext i
      simp only [diff]
      omega⟩
  left_inv p := by
    have he (i : Fin d) : ((p.val.2 i).val:ℤ) - (p.val.1 i).val = h i :=
      congrFun (mem_filter.mp p.property).2 i
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> apply Fin.ext <;> dsimp only <;> have := he i <;> omega
  right_inv t := by
    funext i
    exact Fin.ext (Nat.add_sub_cancel _ _)

theorem pairs_card (n : ℕ) (h : Grid d) : (pairsAt n h).card = ∏ i : Fin d, (n-(h i).natAbs) := by
  simpa only [Fintype.card_coe,Fintype.card_pi,Fintype.card_fin] using Fintype.card_congr (pairEquiv n h)

theorem scaled_side (hn : 0 < n) (a : ℤ) :
    ((n-a.natAbs:ℕ):ℝ) = n * sideWeight n a := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (a.natAbs:ℝ) = |(a:ℝ)| := by rw [Int.cast_natAbs,Int.cast_abs]
  have hmul : (n:ℝ) * (1 - |(a:ℝ)|/n) = n - |(a:ℝ)| := by field_simp
  rw [sideWeight,mul_max_of_nonneg _ _ hn'.le,hmul,mul_zero]
  by_cases h : a.natAbs ≤ n
  · have ha : (a.natAbs:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.cast_sub h,he,max_eq_left (sub_nonneg.mpr (he ▸ ha))]
  · have ha : (n:ℝ) ≤ a.natAbs := by exact_mod_cast (le_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,max_eq_right (sub_nonpos.mpr (he ▸ ha))]

theorem ordered_pair_card (hn : 0 < n) (h : Grid d) :
    ((pairsAt n h).card:ℝ) = (n:ℝ)^d * window n h := by
  rw [pairs_card,Nat.cast_prod]
  simp only [scaled_side hn,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,window]

theorem window_zero (hn : 0 < n) {z : Grid d} (hz : z ∉ offsets d n) : window n z = 0 := by
  have he : pairsAt n z = ∅ := by
    ext p
    have ho : p ∉ pairsAt n z := fun h => hz ((mem_offsets z).mpr ⟨p.1,p.2,(mem_filter.mp h).2⟩)
    simp [ho]
  have hh := ordered_pair_card hn z
  rw [he,card_empty,Nat.cast_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

theorem box_pair_sum (hn : 0 < n) (C : Grid d → ℝ) :
    (∑ x : Site d n, ∑ y : Site d n, C (diff x y)) = (n:ℝ)^d * ∑' h, window n h * C h := by
  let f := fun z : Site d n × Site d n => diff z.1 z.2
  have hc (p : Site d n × Site d n) : C (f p) =
      ∑ h ∈ offsets d n, if f p = h then C h else 0 := by
    rw [sum_ite_eq,if_pos ((mem_offsets _).mpr ⟨p.1,p.2,rfl⟩)]
  have hz (h : Grid d) (hh : h ∉ offsets d n) : window n h * C h = 0 := by
    rw [window_zero hn hh,zero_mul]
  rw [tsum_eq_sum hz,mul_sum,← Fintype.sum_prod_type (fun p : Site d n × Site d n => C (f p))]
  simp_rw [hc]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((pairsAt n h).card:ℝ) * C h = _
  rw [ordered_pair_card hn,mul_assoc]

theorem window_box_mass (hn : 0 < n) (C : Grid d → ℝ) (hc : Summable C) (hz : (∑' h, C h) = 0) :
    |(∑ x : Site d n, ∑ y : Site d n, C (diff x y)) / (n:ℝ)^d| ≤ boundaryLoss C n := by
  rw [box_pair_sum hn,mul_div_cancel_left₀ _ (by positivity)]
  exact residual_mass hc hz n

#print axioms pairsAt
#print axioms pairEquiv
#print axioms pairs_card
#print axioms scaled_side
#print axioms ordered_pair_card
#print axioms window_zero
#print axioms box_pair_sum
#print axioms window_box_mass
end Paper1.Closure
end
