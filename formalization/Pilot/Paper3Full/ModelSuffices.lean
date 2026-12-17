import Pilot.Paper3Full.ModelDominated
import Pilot.Paper3Full.PoissonStep
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Paper 3, eq:criterion. Successful mass tests at all stages suffice for
one pair of time and space rules that produces the entire step profile. -/
open MeasureTheory Set Real Filter Paper3.ModelDominated Paper3.PoissonStep
open Paper3.PoissonMarked Paper3.GhostOverlap
open Paper3.BallSlice (E V)
open scoped ENNReal Topology
noncomputable section
namespace Paper3.ModelSuffices
variable {d : ℕ} {h k r s B : ℝ}

/-- The passing direction uses no scalar sufficient budget. -/
theorem exists_step_of_passes (d : ℕ) (_hd : 0 < d) (hh : h ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hp : Passes d h (V d/r)) :
    ∃ (p : ℝ → ℝ) (b : E d → ℝ), Measurable p ∧ (∀ t, p t ∈ Icc (0:ℝ) 1) ∧
      Measurable b ∧ Integrable b ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧
      (∀ x y, ‖x‖ = ‖y‖ → b x = b y) ∧ (∀ x, b (-x) = b x) ∧
      (∀ x, ‖x‖ ≤ 1 → b x = 1) ∧ mass p (∫ z, b z) = ENNReal.ofReal (h*r/V d) ∧
      ∀ x, pairDensity p b x = if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal ((h*r/V d)^2) := by
  have hB := div_pos (BallSlice.V_pos d) hr.1
  obtain ⟨b,hb,hj,he,hrad,heven,_⟩ := least_of_passes hh hB hp
  have heq : h / (V d/r) = h*r/V d := by rw [div_div_eq_mul_div]
  refine ⟨passRule h (V d/r) (∫ z, b z), b,pass_meas _ _ _,pass_mem h hb.mass,
    hb.meas,hb.int,hb.box,hrad,heven,ball_value hb hj,?_,?_⟩
  · rw [pass_mass hh hB,heq]
  · intro x
    rw [step_density hh hB hb hj he,heq]

/-- Making the temporal cutoff later increases the survival function
of the minimum on the original integration interval. -/
theorem survival_mono {S T t : ℝ} (hs : 0 < S) (hst : S ≤ T) (ht : t ∈ Icc (0:ℝ) S) :
    Ghost.survival S t ≤ Ghost.survival T t := by
  have hts := exp_le_exp.mpr (neg_le_neg ht.2)
  have htt := exp_le_exp.mpr (neg_le_neg (ht.2.trans hst))
  have hst' := exp_le_exp.mpr (neg_le_neg hst)
  have ht' := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  unfold Ghost.survival
  rw [max_eq_left (sub_nonneg.mpr hts),max_eq_left (sub_nonneg.mpr htt)]
  apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hts) (Ghost.Hpos hs).le)
  rw [div_le_div_iff₀ (Ghost.Hpos hs) (Ghost.Hpos (hs.trans_le hst))]
  unfold Ghost.H
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hst')]

theorem finite_response_mono {S T z : ℝ} (hs : 0 < S) (hst : S ≤ T) (hz : 0 ≤ z) :
    Ghost.F S z ≤ Ghost.F T z := by
  have hi (u : ℝ) : Continuous (fun t => exp (z*t) * Ghost.survival u t) :=
    Continuous.mul (by fun_prop) (Ghost.cont_surv u)
  have hle : Ghost.A S z ≤ Ghost.A T z := by
    unfold Ghost.A
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hi T).intervalIntegrable 0 S) ((hi T).intervalIntegrable S T)]
    refine le_add_of_le_of_nonneg ?_ (intervalIntegral.integral_nonneg hst
      (fun t _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))
    apply intervalIntegral.integral_mono_on hs.le ((hi S).intervalIntegrable _ _)
      ((hi T).intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_left (survival_mono hs hst ht) (exp_pos _).le
  have hD : Ghost.D S z ≤ Ghost.D T z := add_le_add_left (mul_le_mul_of_nonneg_left hle hz) _
  exact sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le (Ghost.D_ge hs hz)) hD) _

theorem response_mono_h {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hk : k ∈ Ioc (0:ℝ) 1) (hkh : k ≤ h) : response k z ≤ response h z := by
  by_cases e : h = 1
  · rw [e]
    conv_rhs => rw [response,if_pos rfl]
    exact (response_bound hk hz).2.1.trans ((mul_le_mul_of_nonneg_right
      (ModelOptimum.mean_range ⟨hk.1.le,hk.2⟩).2 hz.1).trans_eq (by ring))
  have hl := lt_of_le_of_ne hh.2 e
  have hk' := hkh.trans_lt hl
  rw [response,if_neg hk'.ne,response,if_neg e]
  exact finite_response_mono (time_pos hk hk'.ne) (neg_le_neg
    (Real.log_le_log (sub_pos.mpr hl) (sub_le_sub_left hkh _))) hz.1

theorem passes_smaller_h (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hk : k ∈ Ioc (0:ℝ) 1)
    (hkh : k ≤ h) (hp : Passes d h B) : Passes d k B := by
  obtain ⟨u,hu,hju,he,_⟩ := least_of_passes hh hB hp
  apply passes_of_dominated hk hB hu (Eventually.of_forall hju)
  refine Eventually.of_forall fun x => le_trans ?_ (congrFun he x).ge
  exact add_le_add_left (mul_le_mul_of_nonneg_left (response_mono_h (ratio_mem hB hu x) hh hk hkh)
    (sub_nonneg.mpr (unit_box d x).2)) _

theorem passes_downward (hh : h ∈ Ioc (0:ℝ) 1) (hk : k ∈ Ioc (0:ℝ) 1)
    (hkh : k ≤ h) (hs : 0 < s) (hsr : s ≤ r) (hp : Passes d h (V d/r)) :
    Passes d k (V d/s) :=
  passes_smaller_h hh (div_pos (BallSlice.V_pos d) hs) hk hkh (passes_smaller_r hh hs hsr hp)

/-- Every positive target strictly below a passing strength occurs already
with a finite horizon, including when the original witness uses h=1. -/
theorem finite_horizon_below {η : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hp : Passes d h (V d/r)) (hη : η ∈ Ioo 0 (h*r)) :
    ∃ k ∈ Ioo (0:ℝ) 1, Passes d k (V d/r) ∧ k*r = η := by
  have hk := div_pos hη.1 hr.1
  have hkh := (div_lt_iff₀ hr.1).mpr hη.2
  have hk1 := hkh.trans_le hh.2
  exact ⟨η/r,⟨hk,hk1⟩,passes_smaller_h hh (div_pos (BallSlice.V_pos d) hr.1)
    ⟨hk,hk1.le⟩ hkh.le hp,div_mul_cancel₀ _ hr.1.ne'⟩

/-- The linear envelope also controls the removable singularity in eq:m. -/
theorem mean_half (hh : h ∈ Icc (0:ℝ) 1) : ModelOptimum.m h ≤ h/2 := by
  rcases hh.1.eq_or_lt with e|h0
  · norm_num [← e,ModelOptimum.m]
  rcases hh.2.eq_or_lt with e|h1
  · rw [e,endpoint]
  let g : ℝ → ℝ := fun x => 1-x^2+2*x*log x
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt g (2*(log x+1-x)) x := by
    have hi := hasDerivAt_id' x
    convert (((hasDerivAt_const x (1:ℝ)).sub (hi.pow 2)).add
      ((hi.const_mul 2).mul (Real.hasDerivAt_log hx.ne'))) using 1
    norm_num
    field_simp
    ring
  have hx : 0 < 1-h := sub_pos.mpr h1
  have hx' : 1-h ≤ 1 := sub_le_self _ h0.le
  have ha : AntitoneOn g (Icc (1-h) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x ht => (hd (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun x ht => (hd (hx.trans ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x ht
      rw [(hd (hx.trans ht.1)).deriv]
      linarith only [Real.log_le_sub_one_of_pos (hx.trans ht.1)]
  have hp := ha (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
  rw [show g 1 = 0 by norm_num [g]] at hp
  rw [ModelOptimum.m,div_le_iff₀ (sq_pos_of_pos h0)]
  unfold g at hp
  linarith only [mul_nonneg hx.le hp]

/-- The closed formula for the truncated mean is continuous up to both
endpoints. At zero use the envelope, and at one use x log x. -/
theorem mean_continuous : ContinuousOn ModelOptimum.m (Icc (0:ℝ) 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with e|h0
  · subst x
    have ht : Tendsto (fun h : ℝ => h/2) (𝓝[Icc (0:ℝ) 1] 0) (𝓝 0) := by
      have ht' : ContinuousWithinAt (fun h : ℝ => h/2) (Icc (0:ℝ) 1) 0 := by fun_prop
      simpa using ht'.tendsto
    unfold ContinuousWithinAt
    rw [show ModelOptimum.m 0 = 0 by norm_num [ModelOptimum.m]]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact (ModelOptimum.mean_range ht').1
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact mean_half ht'
  have hl : Continuous fun H : ℝ => (1-H)*log (1-H) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  have hid : ModelOptimum.m = fun H : ℝ => (1/2-2*(1-H)+3/2*(1-H)^2 -
      (1-H)*((1-H)*log (1-H)))/H^2 := by funext H; unfold ModelOptimum.m; ring
  rw [hid]
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (sq_pos_of_pos h0).ne'

#print axioms mean_half
#print axioms mean_continuous
#print axioms exists_step_of_passes
#print axioms survival_mono
#print axioms finite_response_mono
#print axioms response_mono_h
#print axioms passes_smaller_h
#print axioms passes_downward
#print axioms finite_horizon_below
end Paper3.ModelSuffices
end
