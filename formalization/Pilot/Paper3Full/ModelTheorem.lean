import Pilot.Paper3Full.ModelPacking
import Pilot.Paper3Full.ModelIntegrated
import Pilot.Paper3Full.ModelCriterion
import Pilot.Paper3Full.ModelScalar
import Pilot.Paper3Full.ModelTriple

/-! Paper 3, Theorem `thm:model`. The supremum is over independent blocking
rules on the actual marked Poisson space. The upper estimates are applied
to the least solution of the necessary tests, whose mass can be below budget. -/
open MeasureTheory Real Set Filter Asymptotics
open Paper3.ModelCriterion Paper3.Construction Paper3.ModelOptimum Paper3.GhostOverlap
open Paper3.BallSlice (V V_pos)
open scoped Topology
noncomputable section
namespace Paper3.ModelTheorem
set_option maxHeartbeats 1200000
variable {d : ℕ}

theorem upper_strict (hd : 0 < d) : U d ≤ A d + (1-A d)*exp (-(1/2)) := by
  apply upper_of_passes hd
  intro H r hh hr hp
  let B := V d / r
  have hB : 0 < B := div_pos (V_pos d) hr.1
  obtain ⟨b,hb,hj,he,_,hcore,_⟩ := ModelPacking.exists_packed hd hh hB hp
  have hl : (∫ x, b x) ∈ Icc (0:ℝ) B := ⟨integral_nonneg fun x => (hb.box x).1,hb.mass⟩
  have hvr : V d/B = r := ModelScalar.ratio (V_pos d) rfl
  exact ModelScalar.strict_bound hh (overlap_mem hd) hB hvr hl hcore
    (ModelIntegrated.linear_mass hh hB hb hj he)

theorem upper_error (hd : 0 < d) : U d ≤ P (A d)+7*κ^d/(8*(1-A d)) := by
  by_cases hd3 : d ≤ 3
  · exact small_dim hd hd3
  apply upper_of_passes hd
  intro H r hh hr hp
  let B := V d / r
  have hB : 0 < B := div_pos (V_pos d) hr.1
  obtain ⟨b,hb,hj,he,hev,_,henergy⟩ := ModelPacking.exists_packed hd hh hB hp
  have hl : (∫ x, b x) ∈ Icc (0:ℝ) B := ⟨integral_nonneg fun x => (hb.box x).1,hb.mass⟩
  have hvr : V d/B = r := ModelScalar.ratio (V_pos d) rfl
  have hk := pow_nonneg ((sq_nonneg (7/8:ℝ)).trans kappa_lb.le) d
  have hu := ModelIntegrated.dominated_unit_good hb hj
  have hej : ∀ x, unitKernel d (-x) = unitKernel d x := by
    intro x
    simp [unitKernel,Set.indicator,BallSlice.B,Metric.mem_closedBall,dist_zero_right]
  have hc := ModelTriple.defect hb hu hj hev hej (div_nonneg (slope_nonneg hh) hB.le)
    (ModelIntegrated.excess_le hh hB hb hj he)
  have hgain : gain volume (unitKernel d) = A d * (V d)^2 := by
    rw [A,overlap,unit_mass,div_mul_cancel₀ _ (pow_ne_zero 2 (V_pos d).ne')]
  rw [hgain] at hc
  exact ModelScalar.error_bound hh (overlap_mem hd) hB hvr hr.2 hl hk hc (henergy (by omega))
    (ModelIntegrated.quad_mass hh hB hb hj he)

theorem A_ball (d : ℕ) : A d = ballOverlap d := overlap_law d

theorem model_expansion :
    (fun d : ℕ => U d - (cStar+A d*coeff H₀)) =O[atTop] (fun d : ℕ => κ^d) := by
  apply IsBigO.of_bound (5001*144+2:ℝ)
  have hv : Tendsto ballOverlap atTop (𝓝 0) := FPSProbability.overlap_vanishes
  filter_upwards [eventually_gt_atTop (0:ℕ), hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with d hd hh
  have hhalf : ballOverlap d < 1/2 := hh
  have he := optimized_expansion (overlap_fast hd).1 hhalf.le
  have hlo := lower hd
  have hu := upper_error hd
  rw [A_ball] at hlo hu ⊢
  have hk := pow_nonneg ((sq_nonneg (7/8:ℝ)).trans kappa_lb.le) d
  have hub : 7*κ^d/(8*(1-ballOverlap d)) ≤ 2*κ^d := by
    rw [div_le_iff₀ (by linarith only [hhalf])]
    linarith only [mul_le_mul_of_nonneg_right hhalf.le hk,hk]
  have hnn : 0 ≤ U d - (cStar+ballOverlap d*coeff H₀) := sub_nonneg.mpr ((sub_nonneg.mp he.1).trans hlo)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hnn,abs_of_nonneg hk]
  linarith only [hu,hub,he.2,squared_overlap hd]

theorem model :
    (∀ d : ℕ, 0 < d → P (A d) ≤ U d ∧ U d ≤ P (A d)+7*κ^d/(8*(1-A d)) ∧
      U d ≤ A d+(1-A d)*exp (-(1/2)) ∧ U d ≤ etaStar d) ∧
    (∃! x : ℝ, x ∈ Ioo (0:ℝ) 1 ∧ 1-x^2 + 2*x*(2-x)*log x = 0) ∧
    (x₀ ∈ Ioo (0:ℝ) 1 ∧ N x₀ = 0) ∧
    ((fun d : ℕ => U d - (cStar+A d*(H₀*m H₀*(1-m H₀)^2))) =O[atTop] (fun d : ℕ => κ^d)) ∧
    (A ~[atTop] (fun d : ℕ => (3*√3)/√(2*π*(d:ℝ))*(√3/2)^d)) ∧
    0.5253752166 < cStar ∧ cStar < 0.5253752167 := by
  refine ⟨fun _ hd => ⟨lower hd,upper_error hd,upper_strict hd,upper hd⟩,
    unique_root,⟨interior_root,at_root⟩,model_expansion,?_,narrow⟩
  rw [show A = ballOverlap from funext A_ball]
  exact ball_overlap_asymptotic

#print axioms upper_strict
#print axioms upper_error
#print axioms A_ball
#print axioms model_expansion
#print axioms model
end Paper3.ModelTheorem
end
