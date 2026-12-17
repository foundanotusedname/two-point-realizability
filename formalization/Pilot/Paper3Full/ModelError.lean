import Pilot.Paper3Full.OptimizedExpansion

/-! Error propagation from the three normalized convolution integrals of
Section 4. This module separates the scalar estimates from the analytic
bounds on the kernels. -/
open Set
noncomputable section
namespace Paper3.ModelOptimum

/-- C is the normalized integral on the hard core, X the cross term and Y
the term quadratic in the excess kernel. K denotes the dimensional error. -/
theorem core_error {H A r C X Y K : ℝ} (hh : H ∈ Icc (0:ℝ) 1)
    (hk : 0 ≤ K) (hc : C = A*r^2 + 2*X + Y)
    (hx : X^2 ≤ K * (m H ^ 2 * K)) (hy : Y ≤ m H ^ 2 * K) :
    C ≤ A*r^2 + (2*m H + m H^2)*K := by
  have h0 := mul_nonneg (mean_range hh).1 hk
  have h1 : X ≤ m H * K := by
    by_contra! h
    have h2 := mul_pos (sub_pos.mpr h) (show 0 < X + m H*K by linarith)
    nlinarith only [hx,h2]
  linarith only [hc,h1,hy]

/-- The mass bound is used at the endpoint of the increasing quadratic
L - m L² on [0,1]. -/
theorem error_quadratic {H A r L C Q K : ℝ} (hh : H ∈ Icc (0:ℝ) 1)
    (hl : L ∈ Icc (0:ℝ) 1) (hk : 0 ≤ K) (hq : Q ≤ K)
    (hc : C ≤ A*r^2 + (2*m H + m H^2)*K)
    (hstep : r + m H*(L^2-C) - m H^2*Q ≤ L) :
    r + m H*(1-A*r^2) ≤ 1 + 7*K/8 := by
  obtain ⟨hm,hu⟩ := mean_range hh
  have h1 : 0 ≤ 1-m H*(1+L) := by nlinarith [hl.1,hl.2]
  have h2 := mul_nonneg (sub_nonneg.mpr hl.2) h1
  have h3 : 3*m H^2+m H^3 ≤ 7/8 := by
    have ha := pow_le_pow_left₀ hm hu 2
    have hb := pow_le_pow_left₀ hm hu 3
    linarith only [ha,hb]
  linarith only [hstep, h2, mul_le_mul_of_nonneg_right h3 hk,
    mul_le_mul_of_nonneg_left hc hm, mul_le_mul_of_nonneg_left hq (sq_nonneg (m H))]

theorem model_error_estimate {H A r L C Q X Y K : ℝ} (hh : H ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ A) (hu : A < 1) (hr : r ≤ 1) (hl : L ∈ Icc (0:ℝ) 1)
    (hk : 0 ≤ K) (hq : Q ≤ K) (hc : C = A*r^2+2*X+Y)
    (hx : X^2 ≤ K*(m H^2*K)) (hy : Y ≤ m H^2*K)
    (hstep : r + m H*(L^2-C) - m H^2*Q ≤ L) :
    H*r ≤ P A + 7*K/(8*(1-A)) := by
  have hcore := core_error hh hk hc hx hy
  have he := error_quadratic hh hl hk hq hcore hstep
  have hbound := OverlapBudget.root_stability (mean_range hh).1 (mean_range hh).2
    ha hu hr (by positivity : 0 ≤ 7*K/8) he
  have hp : scalar A H ≤ P A := (max_attained ha hu).2 ⟨H,hh,rfl⟩
  have hnonneg : 0 ≤ (7*K/8)/(1-A) := div_nonneg (by positivity) (by linarith)
  have hlast := mul_le_mul_of_nonneg_right hh.2 hnonneg
  unfold scalar at hp
  have hden : 0 < 1-A := sub_pos.mpr hu
  rw [show 7*K/(8*(1-A)) = (7*K/8)/(1-A) by field_simp]
  linarith only [hp,hlast,mul_le_mul_of_nonneg_left hbound hh.1]

#print axioms core_error
#print axioms error_quadratic
#print axioms model_error_estimate
end Paper3.ModelOptimum
end
