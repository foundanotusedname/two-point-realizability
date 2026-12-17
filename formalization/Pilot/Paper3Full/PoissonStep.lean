import Pilot.Paper3Full.GhostOverlap
import Pilot.Paper3Full.PoissonBudget
import Pilot.Paper3Full.PoissonFiniteTime
import Pilot.Paper3Full.PoissonInfiniteTime

/-! Paper 3, thm:lower. The same pass rule at all spatial displacements
matches the intensity and the full pointwise ordered-pair density. -/
open MeasureTheory Real Set Paper3.GhostOverlap Paper3.PoissonBudget
open Paper3.PoissonMarked
open Paper3.BallSlice (E V)
open scoped ENNReal Convolution
noncomputable section
namespace Paper3.PoissonStep
set_option maxHeartbeats 1000000
variable {h r B L C : ℝ} {d : ℕ} {b : E d → ℝ}

def passRule (h B L : ℝ) : ℝ → ℝ :=
  if h = 1 then allTime B L else cutoff B L (-log (1-h))

theorem pass_meas (h B L : ℝ) : Measurable (passRule h B L) := by
  unfold passRule
  split
  · exact allTime_meas _ _
  · exact cutoff_meas _ _ _

theorem pass_mem (h : ℝ) (hL : L ≤ B) (t : ℝ) : passRule h B L t ∈ Icc (0:ℝ) 1 := by
  unfold passRule
  split
  · exact allTime_mem hL t
  · exact cutoff_mem hL _ t

theorem horizon (hh : h < 1) : Ghost.H (-log (1-h)) = h := by
  rw [Ghost.H,neg_neg,Real.exp_log (sub_pos.mpr hh),sub_sub_cancel]

theorem pass_mass (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (L : ℝ) :
    mass (passRule h B L) L = ENNReal.ofReal (h/B) := by
  by_cases e : h = 1
  · rw [passRule,if_pos e,e,allTime_mass hB]
  rw [passRule,if_neg e,cutoff_mass hB (time_pos hh e).le]
  exact congrArg (fun x => ENNReal.ofReal (x/B)) (horizon (lt_of_le_of_ne hh.2 e))

/-- The direct escape factor cancels the time overlap enhancement.
In the untruncated case its denominator is at least one. -/
theorem pass_pair (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hC : C ∈ Icc 0 B) (L : ℝ) :
    ENNReal.ofReal (1-response h (C/B)) * pairTime (passRule h B L) L C =
      ENNReal.ofReal ((h/B)^2) := by
  have hz : C/B ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hC.1 hB.le,(div_le_one hB).mpr hC.2⟩
  have hn := sub_nonneg.mpr (response_bound hh hz).2.2
  by_cases e : h = 1
  · rw [passRule,if_pos e,PoissonInfiniteTime.allTime_pair hB hC.2,← ENNReal.ofReal_mul hn,
      response,if_pos e,e]
    have he : 0 < 2-C/B := by linarith [hz.2]
    congr 1
    calc
      _ = ((2-C/B)*(2-C/B)⁻¹)*(1/B)^2 := by
        rw [div_eq_mul_inv (2:ℝ) (2-C/B)]
        ring
      _ = _ := by rw [mul_inv_cancel₀ he.ne',one_mul]
  have ht := time_pos hh e
  have hd := zero_lt_one.trans_le (Ghost.D_ge ht hz.1)
  rw [passRule,if_neg e,pairTime_cutoff hB ht,horizon (lt_of_le_of_ne hh.2 e),
    ← ENNReal.ofReal_mul hn,response,if_neg e,Ghost.F,sub_sub_cancel]
  congr 1
  field_simp

theorem ball_value (hb : Ghost.Good volume B b) (hj : unitKernel d ≤ b)
    (x : E d) (hx : ‖x‖ ≤ 1) : b x = 1 := by
  have he : unitKernel d x = 1 := by
    simp [unitKernel,BallSlice.B,Metric.mem_closedBall,dist_zero_right,hx]
  exact le_antisymm (hb.box x).2 (he.symm.trans_le (hj x))

theorem outside_value (he : b = update volume h B (unitKernel d) b)
    (x : E d) (hx : ¬ ‖x‖ ≤ 1) : b x = response h ((b ⋆ b) x / B) := by
  have hj : unitKernel d x = 0 := by
    simp [unitKernel,BallSlice.B,Metric.mem_closedBall,dist_zero_right,hx]
  have ht := congrFun he x
  unfold update at ht
  rw [hj,zero_add,sub_zero,one_mul] at ht
  exact ht

theorem step_density (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Ghost.Good volume B b)
    (hj : unitKernel d ≤ b) (he : b = update volume h B (unitKernel d) b) (x : E d) :
    pairDensity (passRule h B (∫ z, b z)) b x =
      if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal ((h/B)^2) := by
  unfold pairDensity
  by_cases hx : ‖x‖ ≤ 1
  · rw [if_pos hx,ball_value hb hj x hx,sub_self,ENNReal.ofReal_zero,zero_mul]
  rw [if_neg hx,outside_value he x hx]
  exact pass_pair hh hB (Ghost.conv_box hb x) _

/-- The two time integrals and the spatial kernel are realized by one
measurable pair of rules, including the endpoint h = 1. -/
theorem exists_step (d : ℕ) (hd : 0 < d) (hh : h ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hbudget : r + ModelOptimum.m h * (1-(1-Paper3.FPS.q d)*r^2) ≤ 1) :
    ∃ (p : ℝ → ℝ) (b : E d → ℝ), Measurable p ∧ (∀ t, p t ∈ Icc (0:ℝ) 1) ∧
      Measurable b ∧ Integrable b ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧
      (∀ x y, ‖x‖ = ‖y‖ → b x = b y) ∧ (∀ x, b (-x) = b x) ∧
      (∀ x, ‖x‖ ≤ 1 → b x = 1) ∧ mass p (∫ z, b z) = ENNReal.ofReal (h*r/V d) ∧
      ∀ x, pairDensity p b x = if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal ((h*r/V d)^2) := by
  obtain ⟨b,hb,hj,he,hrad,heven,_⟩ := ball_fixed_point d hd hh hr hbudget
  have hB := div_pos (BallSlice.V_pos d) hr.1
  have heq : h / (V d/r) = h*r/V d := by rw [div_div_eq_mul_div]
  refine ⟨passRule h (V d/r) (∫ z, b z), b,pass_meas _ _ _,pass_mem h hb.mass,
    hb.meas,hb.int,hb.box,hrad,heven,ball_value hb hj,?_,?_⟩
  · rw [pass_mass hh hB,heq]
  · intro x
    rw [step_density hh hB hb hj he,heq]

#print axioms passRule
#print axioms pass_meas
#print axioms pass_mem
#print axioms horizon
#print axioms pass_mass
#print axioms pass_pair
#print axioms ball_value
#print axioms outside_value
#print axioms step_density
#print axioms exists_step
end Paper3.PoissonStep
end
