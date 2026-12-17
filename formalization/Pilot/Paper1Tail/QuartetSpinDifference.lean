import Pilot.Paper1Tail.QuartetSpinCorrelation

/-! The contributions of the two shapes, including the diagonal and both
orientations of each difference. Coincident differences add with multiplicity. -/
open Paper1Full.Resampling Finset
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {h u e y : Grid d} {c : Grid d → ℝ}

def atom (h y : Grid d) : ℝ := if h = y then 1 else 0

def both (h y : Grid d) : ℝ := atom h y + atom (-h) y

theorem both_neg (h y : Grid d) : both (-h) y = both h y := by
  rw [both,both,neg_neg,add_comm]

theorem orderedWeight_expand (S : Finset (Grid d)) (c : Grid d → ℝ) (y : Grid d) :
    orderedWeight S c y = ∑ a ∈ S, ∑ b ∈ S, c a * c b * atom (b-a) y := by
  simp only [orderedWeight,atom,mul_ite,mul_one,mul_zero]

theorem orderedWeight_pair (hh : h ≠ 0) (h₀ : c 0 = 1) (hh' : c h = -1) (y : Grid d) :
    orderedWeight {0,h} c y = 2 * atom 0 y - both h y := by
  have h₁ : (0:Grid d) ∉ ({h} : Finset (Grid d)) := by simp [hh.symm]
  simp only [orderedWeight_expand,sum_insert h₁,sum_singleton,h₀,hh',both,sub_zero,sub_self,zero_sub]
  ring

theorem orderedWeight_quartet (hh : h ≠ 0) (hu : u ≠ 0) (huh : u ≠ h)
    (hv : u+e ≠ 0) (hvh : u+e ≠ h) (hvu : u+e ≠ u)
    (h₀ : c 0 = 1) (hh' : c h = 1) (hu' : c u = -1) (hv' : c (u+e) = -1) (y : Grid d) :
    orderedWeight {0,h,u,u+e} c y =
      4 * atom 0 y + both h y + both e y - both u y - both (u+e) y -
        both (h-u) y - both (h-u-e) y := by
  have h₁ : (0:Grid d) ∉ ({h,u,u+e} : Finset (Grid d)) := by simp [hh.symm,hu.symm,hv.symm]
  have h₂ : h ∉ ({u,u+e} : Finset (Grid d)) := by simp [huh.symm,hvh.symm]
  have h₃ : u ∉ ({u+e} : Finset (Grid d)) := by simp only [mem_singleton,hvu.symm,not_false_eq_true]
  have ha : u-h = -(h-u) := by abel
  have hb : u+e-h = -(h-u-e) := by abel
  have hc : h-(u+e) = h-u-e := by abel
  have hd : u-(u+e) = -e := by abel
  simp only [orderedWeight_expand,sum_insert h₁,sum_insert h₂,sum_insert h₃,sum_singleton,
    h₀,hh',hu',hv',both,sub_zero,sub_self,zero_sub,ha,hb,hc,hd,add_sub_cancel_left]
  ring

theorem orderedWeight_pair_off (hh : h ≠ 0) (h₀ : c 0 = 1) (hh' : c h = -1) (hy : y ≠ 0) :
    orderedWeight {0,h} c y = -both h y := by
  rw [orderedWeight_pair hh h₀ hh',atom,if_neg hy.symm,mul_zero,zero_sub]

theorem orderedWeight_quartet_off (hh : h ≠ 0) (hu : u ≠ 0) (huh : u ≠ h)
    (hv : u+e ≠ 0) (hvh : u+e ≠ h) (hvu : u+e ≠ u)
    (h₀ : c 0 = 1) (hh' : c h = 1) (hu' : c u = -1) (hv' : c (u+e) = -1) (hy : y ≠ 0) :
    orderedWeight {0,h,u,u+e} c y = both h y + both e y - both u y - both (u+e) y -
        both (h-u) y - both (h-u-e) y := by
  rw [orderedWeight_quartet hh hu huh hv hvh hvu h₀ hh' hu' hv',atom,if_neg hy.symm,mul_zero,zero_add]

#print axioms both_neg
#print axioms orderedWeight_expand
#print axioms orderedWeight_pair
#print axioms orderedWeight_quartet
#print axioms orderedWeight_pair_off
#print axioms orderedWeight_quartet_off
end Paper1Tail.QuartetSpin
end
