import Pilot.Paper3Full.ModelError
import Pilot.Paper3Full.ModelResponse

/-! Scalar estimates for the two model bounds. L, C, Q here have their
original units. In particular the least solution may have L < B. -/
open Set Real Paper3.ModelOptimum
noncomputable section
namespace Paper3.ModelScalar
set_option maxHeartbeats 1200000
variable {H A r V B L C Q K : ℝ}

theorem ratio (hv : 0 < V) (he : B = V/r) : V/B = r := by
  rw [he,div_div_eq_mul_div,mul_div_cancel_left₀ _ hv.ne']

theorem strict_bound (hh : H ∈ Ioc (0:ℝ) 1) (ha : A ∈ Ioo (0:ℝ) 1) (hB : 0 < B)
    (hr : V/B = r) (hl : L ∈ Icc 0 B) (hc : C ≤ A*L^2)
    (hs : V + ((1-exp (-m H))/B)*(L^2-C) ≤ L) :
    H*r ≤ A+(1-A)*exp (-(1/2)) := by
  let a := 1-exp (-m H)
  have hm := mean_range (show H ∈ Icc (0:ℝ) 1 from ⟨hh.1.le,hh.2⟩)
  have ha0 : 0 ≤ a := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hm.1))
  have ha1 : a ≤ 1/2 := by
    unfold a
    linarith only [add_one_le_exp (-m H),hm.2]
  have hcoef : a*(1-A) ≤ 1/2 := (mul_le_of_le_one_right ha0 (by linarith [ha.1])).trans ha1
  have hlin : V*B + a*(L^2-C) ≤ L*B := by
    have h := mul_le_mul_of_nonneg_right hs hB.le
    change (V + (a/B)*(L^2-C))*B ≤ L*B at h
    rwa [add_mul,mul_right_comm (a/B),div_mul_cancel₀ _ hB.ne'] at h
  have hm1 : 0 ≤ B - a*(1-A)*(B+L) := by
    apply sub_nonneg.mpr
    apply (mul_le_mul_of_nonneg_right hcoef (add_nonneg hB.le hl.1)).trans
    have hle : L ≤ B := hl.2
    linarith only [hle]
  have hh1 : V*B + a*(1-A)*B^2 ≤ B^2 := by
    linarith only [hlin,mul_le_mul_of_nonneg_left hc ha0,mul_nonneg (sub_nonneg.mpr hl.2) hm1]
  apply ModelResponse.model_upper hh ⟨ha.1.le,ha.2.le⟩
  rw [← hr]
  change a*(1-A) ≤ 1 - V/B
  rw [le_sub_comm,div_le_iff₀ hB]
  apply le_of_mul_le_mul_right _ hB
  linarith only [hh1]

theorem error_bound (hh : H ∈ Ioc (0:ℝ) 1) (ha : A ∈ Ioo (0:ℝ) 1) (hB : 0 < B)
    (hr : V/B = r) (hr1 : r ≤ 1) (hl : L ∈ Icc 0 B) (hk : 0 ≤ K)
    (hc : C ≤ A*V^2 + 2*(m H/B)*Q) (hq : Q ≤ K*B^3)
    (hs : V + (m H/B)*(L^2-C) - (m H^2/B^2)*Q ≤ L) :
    H*r ≤ P A + 7*K/(8*(1-A)) := by
  have hh' : H ∈ Icc (0:ℝ) 1 := ⟨hh.1.le,hh.2⟩
  have hm := mean_range hh'
  have hc' : C/B^2 ≤ A*r^2 + (2*m H + m H^2)*K := by
    rw [← hr,div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := hc
      _ ≤ A*V^2 + 2*(m H/B)*(K*B^3) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) (div_nonneg hm.1 hB.le)))
      _ = (A*(V/B)^2 + (2*m H)*K)*B^2 := by field_simp; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
  have hl' : L/B ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hl.1 hB.le,(div_le_one hB).mpr hl.2⟩
  have hq' := (div_le_iff₀ (show 0 < B^3 by positivity)).mpr hq
  have hs' : r + m H*((L/B)^2-C/B^2) - m H^2*(Q/B^3) ≤ L/B := by
    rw [← hr]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hs hB.le)
    field_simp
    ring
  have he := error_quadratic hh' hl' hk hq' hc' hs'
  have hr' := OverlapBudget.root_stability hm.1 hm.2 ha.1.le ha.2 hr1 (by positivity : 0 ≤ 7*K/8) he
  have hp : scalar A H ≤ P A := (max_attained ha.1.le ha.2).2 ⟨H,hh',rfl⟩
  have hnonneg : 0 ≤ (7*K/8)/(1-A) := div_nonneg (by positivity) (sub_nonneg.mpr ha.2.le)
  have hlast := mul_le_mul_of_nonneg_right hh.2 hnonneg
  unfold scalar at hp
  have hden : 0 < 1-A := sub_pos.mpr ha.2
  rw [show 7*K/(8*(1-A)) = (7*K/8)/(1-A) by field_simp]
  linarith only [hp,hlast,mul_le_mul_of_nonneg_left hr' hh.1.le]

#print axioms ratio
#print axioms strict_bound
#print axioms error_bound
end Paper3.ModelScalar
end
