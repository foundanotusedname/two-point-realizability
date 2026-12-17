import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Convolution
import Mathlib.Tactic

open Real Set MeasureTheory Filter
noncomputable section
namespace Paper3.Ghost
set_option maxHeartbeats 1000000

def H (T : ℝ) := 1-exp (-T)
def m (T : ℝ) := (1/2-2*exp (-T)+(3/2+T)*exp (-T)^2) / H T ^2
def survival (T t : ℝ) := (max (exp (-t) - exp (-T)) 0 / H T)^2

theorem Hpos {T : ℝ} (hT : 0 < T) : 0 < H T :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

theorem submultiplicative {T t s : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    survival T (t+s) ≤ survival T t * survival T s := by
  have h := Hpos hT
  have ht' : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hs' : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold survival
  rw [← mul_pow, neg_add, exp_add]
  apply pow_le_pow_left₀ (div_nonneg (le_max_right _ _) h.le)
  rw [div_mul_div_comm, div_le_div_iff₀ h (by positivity), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.le
  rw [max_mul_of_nonneg _ _ h.le, zero_mul]
  apply max_le _ (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  by_cases hf : exp (-t)*exp (-s) ≤ exp (-T)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) h.le)
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have a : exp (-T) ≤ exp (-t) := by nlinarith [exp_pos (-t)]
  have b : exp (-T) ≤ exp (-s) := by nlinarith [exp_pos (-s)]
  rw [max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr b)]
  unfold H
  linarith only [mul_nonneg (exp_pos (-T)).le (mul_nonneg (sub_nonneg.mpr ht')
    (sub_nonneg.mpr hs'))]

theorem two_falls_short : H 2 * (1-m 2) < 52536/100000 := by
  have h := Hpos (T:=2) (by norm_num)
  have he : exp (-2) < 135336/1000000 := by
    rw [show (-2:ℝ) = -(1+1) by norm_num, exp_neg,exp_add, ← one_div]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [exp_one_gt_d9]
  have hl : 135335/1000000 < exp (-2) := by
    rw [show (-2:ℝ) = -(1+1) by norm_num, exp_neg,exp_add, ← one_div]
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  unfold m
  rw [show H 2 * (1 - (1/2 - 2*exp (-2)+(3/2+2)*exp (-2)^2)/H 2^2) =
    (H 2 ^ 2 - (1/2 - 2*exp (-2)+(3/2+2)*exp (-2)^2))/H 2 by field_simp; ring]
  rw [div_lt_iff₀ h]
  unfold H
  nlinarith [pow_le_pow_left₀ (by norm_num) hl.le 2]

theorem numeric : 52536/100000 < H (log 8) * (1-m (log 8)) := by
  have he : exp (-log 8) = 1/8 := by rw [exp_neg, exp_log (by norm_num),one_div]
  have hu : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  unfold H m
  unfold H
  rw [he,hu]
  norm_num
  linarith [log_two_lt_d9]


@[fun_prop]
theorem cont_surv (T : ℝ) : Continuous (survival T) := by
  unfold survival
  fun_prop

def residual (T t : ℝ) := ∫ u in t..T, survival T u
def A (T z : ℝ) := ∫ u in (0:ℝ)..T, exp (z*u) * survival T u
def D (T z : ℝ) := 1 + z * A T z
def F (T z : ℝ) := 1 - 1 / D T z

theorem mean {T : ℝ} (hT : 0 < T) : residual T 0 = m T := by
  let f := fun x : ℝ => (-(exp (-x)^2)/2 + 2 * exp (-T) * exp (-x)
      + exp (-T)^2 * x) / H T ^ 2
  have h : residual T 0 = f T - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((cont_surv T).intervalIntegrable _ _)
    intro x hx
    rw [uIcc_of_le hT.le] at hx
    have hu := (hasDerivAt_id' x).neg.exp
    have hv := (((hu.pow 2).neg.div_const 2).add (hu.const_mul (2*exp (-T)))).add
      ((hasDerivAt_id' x).const_mul (exp (-T)^2))
    unfold survival f
    rw [max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr (by linarith [hx.2])))]
    convert hv.div_const (H T^2) using 1
    ring
  rw [h]
  unfold f m
  rw [neg_zero,exp_zero]
  ring

theorem residual_le {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    residual T t ≤ m T * survival T t := by
  have hu := intervalIntegral.integral_comp_add_left (a:=0) (b:=T-t) (survival T) t
  rw [add_zero, add_sub_cancel] at hu
  unfold residual
  rw [← hu]
  have hv : (∫ x in (0:ℝ)..T-t, survival T x) ≤ m T := by
    rw [← mean hT]
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith [ht.2])
      (by linarith [ht.1]) _ ((cont_surv T).intervalIntegrable _ _)
    exact Eventually.of_forall fun _ => sq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on (by linarith [ht.2])
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  rw [mul_comm]
  exact submultiplicative hT ht.1 hx.1

theorem residual_deriv (T t : ℝ) :
    HasDerivAt (residual T) (-survival T t) t := by
  exact intervalIntegral.integral_hasDerivAt_left ((cont_surv T).intervalIntegrable t T)
    (cont_surv T).stronglyMeasurable.stronglyMeasurableAtFilter (cont_surv T).continuousAt

theorem A_bound {T z : ℝ} (hT : 0 < T) (hz : 0 ≤ z) :
    A T z ≤ m T * D T z := by
  have hc : Continuous (residual T) := continuous_iff_continuousAt.mpr
    (fun x => (residual_deriv T x).continuousAt)
  have hu : ∀ x : ℝ, HasDerivAt (fun t => exp (z*t)) (z*exp (z*x)) x := by
    intro x
    convert ((hasDerivAt_id' x).const_mul z).exp using 1
    ring
  have hv := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=T) (u:=fun t => exp (z*t)) (v:=residual T)
    (u':=fun t => z*exp (z*t)) (v':=fun t => -survival T t)
    (by fun_prop) hc.continuousOn (fun x _ => hu x) (fun x _ => residual_deriv T x)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have h1 : residual T T = 0 := by simp [residual]
  simp only [mul_neg,intervalIntegral.integral_neg,h1,mul_zero,exp_zero,mean hT,one_mul] at hv
  have hm : (∫ t in (0:ℝ)..T, z * exp (z*t) * residual T t) ≤ (m T * z) * A T z := by
    unfold A
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro x hx
    apply le_trans (mul_le_mul_of_nonneg_left (residual_le hT hx) (by positivity))
    exact le_of_eq (by ring)
  unfold D A at *
  linarith

theorem A_pos {T : ℝ} (hT : 0 < T) (z : ℝ) : 0 ≤ A T z :=
  intervalIntegral.integral_nonneg hT.le fun _ _ =>
    mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem D_ge {T z : ℝ} (hT : 0 < T) (hz : 0 ≤ z) : 1 ≤ D T z :=
  le_add_of_nonneg_right (mul_nonneg hz (A_pos hT z))

theorem F_bound {T z : ℝ} (hT : 0 < T) (hz : 0 ≤ z) :
    0 ≤ F T z ∧ F T z ≤ m T * z ∧ F T z ≤ 1 := by
  have h := D_ge hT hz
  have ht : 0 < D T z := by linarith
  unfold F
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by linarith)), ?_, sub_le_self _ (by positivity)⟩
  rw [sub_le_comm, le_div_iff₀ ht]
  have hh := mul_le_mul_of_nonneg_left (A_bound hT hz) hz
  unfold D at *
  linarith

theorem F_mono {T : ℝ} (hT : 0 < T) : MonotoneOn (F T) (Ici 0) := by
  intro x hx y hy hxy
  have h : A T x ≤ A T y := by
    apply intervalIntegral.integral_mono_on hT.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy ht.1))
      (sq_nonneg _)
  have hd : D T x ≤ D T y := add_le_add_left (mul_le_mul hxy h (A_pos hT _) hy) _
  exact sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le (D_ge hT hx)) hd) _


theorem D_cont (T : ℝ) : Continuous (D T) := by
  have h : Continuous (A T) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun z t => exp (z*t) * survival T t) (s:=fun _ => T)
    · unfold Function.uncurry
      fun_prop
    · exact continuous_const
  exact continuous_const.add (continuous_id.mul h)

theorem F_cont {T z : ℝ} (hT : 0 < T) (hz : 0 ≤ z) : ContinuousAt (F T) z :=
  continuousAt_const.sub (continuousAt_const.div (D_cont T).continuousAt
    (zero_lt_one.trans_le (D_ge hT hz)).ne')

theorem m_nonneg {T : ℝ} (hT : 0 < T) : 0 ≤ m T := by
  rw [← mean hT]
  exact intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _

/- The density of the minimum of two independent truncated exponentials. -/
def density (T x : ℝ) := 2*exp (-x)*(exp (-x)-exp (-T)) / H T ^2

theorem mgf {T : ℝ} (hT : 0 < T) (z : ℝ) :
    (∫ x in (0:ℝ)..T, exp (z*x) * density T x) = D T z := by
  have hu : ∀ x : ℝ, HasDerivAt (fun t => exp (z*t)) (z*exp (z*x)) x := by
    intro x
    convert ((hasDerivAt_id' x).const_mul z).exp using 1
    ring
  let g := fun t => ((exp (-t)-exp (-T))/H T)^2
  have hg : ∀ t, t ≤ T → g t = survival T t := by
    intro t ht
    unfold g survival
    rw [max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
  have hv : ∀ x : ℝ, HasDerivAt g (-density T x) x := by
    intro x
    have ht := ((((hasDerivAt_id' x).neg.exp).sub_const (exp (-T))).div_const (H T)).pow 2
    unfold density
    convert ht using 1
    ring
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=T) (u:=fun t => exp (z*t)) (v:=g)
    (u':=fun t => z*exp (z*t)) (v':=fun t => -density T t)
    (by fun_prop) (by unfold g; fun_prop) (fun x _ => hu x) (fun x _ => hv x)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold density; fun_prop)
  have h0 : g 0 = 1 := by simp [g, ← show H T = 1-exp (-T) from rfl, (Hpos hT).ne']
  have h1 : g T = 0 := by simp [g]
  have h2 : (∫ t in (0:ℝ)..T, z*exp (z*t)*g t) = z*A T z := by
    unfold A
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    simp only [mul_assoc, hg t ht.2]
  rw [h2,h0,h1] at hb
  simp only [mul_neg,intervalIntegral.integral_neg,mul_zero,exp_zero,mul_one] at hb
  unfold D
  linarith

/-! Monotone fixed-budget convolution iteration for real-valued measurable
representatives of positive L¹ functions on a group with right Haar measure.
The unconstrained core term uses the dimension-independent budget V + mB ≤ B. -/

open scoped Topology
variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
variable {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
variable {T B : ℝ} {b c J : G → ℝ}

def conv (μ : Measure G) (b : G → ℝ) (x : G) := ∫ y, b y * b (x-y) ∂μ

def step (μ : Measure G) (T B : ℝ) (J b : G → ℝ) (x : G) :=
  J x + (1-J x) * F T (conv μ b x / B)

structure Good (μ : Measure G) (B : ℝ) (b : G → ℝ) : Prop where
  meas : Measurable b
  box : ∀ x, b x ∈ Icc 0 1
  int : Integrable b μ
  mass : (∫ x, b x ∂μ) ≤ B

omit [μ.IsAddRightInvariant] in
theorem conv_meas (h : Good μ B b) : Measurable (conv μ b) := by
  have hh : StronglyMeasurable (Function.uncurry (fun x y => b y * b (x-y))) := by
    apply Measurable.stronglyMeasurable
    exact (h.meas.comp measurable_snd).mul (h.meas.comp (measurable_fst.sub measurable_snd))
  exact hh.integral_prod_right.measurable

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem slice_int (h : Good μ B b) (x : G) :
    Integrable (fun y => b y * b (x-y)) μ := by
  have hm : Measurable (fun y => b y * b (x-y)) :=
    h.meas.mul (h.meas.comp (measurable_const.sub measurable_id))
  apply h.int.mono' hm.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.box _).1 (h.box _).1)]
  exact mul_le_of_le_one_right (h.box _).1 (h.box _).2

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem conv_box (h : Good μ B b) (x : G) : conv μ b x ∈ Icc 0 B := by
  refine ⟨integral_nonneg (fun y => mul_nonneg (h.box _).1 (h.box _).1), ?_⟩
  exact (integral_mono (slice_int h x) h.int (fun y =>
    mul_le_of_le_one_right (h.box _).1 (h.box _).2)).trans h.mass

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem conv_mono (h : Good μ B b) (k : Good μ B c) (hk : b ≤ c) : conv μ b ≤ conv μ c := by
  intro x
  exact integral_mono (slice_int h x) (slice_int k x)
    (fun y => mul_le_mul (hk _) (hk _) (h.box _).1 (k.box _).1)

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem step_lower (hT : 0 < T) (hB : 0 < B) (hj : Good μ B J) (hb : Good μ B b) :
    J ≤ step μ T B J b := by
  intro x
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hj.box x).2)
    (F_bound hT (div_nonneg (conv_box hb x).1 hB.le)).1)

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem step_mono (hT : 0 < T) (hB : 0 < B) (hj : Good μ B J)
    (h : Good μ B b) (k : Good μ B c) (hk : b ≤ c) :
    step μ T B J b ≤ step μ T B J c := by
  intro x
  have h1 : 0 ≤ conv μ b x/B := div_nonneg (conv_box h x).1 hB.le
  have h2 : 0 ≤ conv μ c x/B := div_nonneg (conv_box k x).1 hB.le
  exact add_le_add_left (mul_le_mul_of_nonneg_left (F_mono hT h1 h2
    (div_le_div_of_nonneg_right (conv_mono h k hk x) hB.le)) (sub_nonneg.mpr (hj.box _).2)) _

theorem step_good (hT : 0 < T) (hB : 0 < B) (hj : Good μ B J)
    (hbudget : (∫ x, J x ∂μ) + m T * B ≤ B) (hb : Good μ B b) :
    Good μ B (step μ T B J b) := by
  have hp := m_nonneg hT
  have hmeas : Measurable (step μ T B J b) := by
    have hf : Measurable (F T) := by
      unfold F
      exact measurable_const.sub (measurable_const.div (D_cont T).measurable)
    exact hj.meas.add ((measurable_const.sub hj.meas).mul
      (hf.comp ((conv_meas hb).div_const B)))
  have hu : ∀ x, step μ T B J b x ∈ Icc 0 1 := by
    intro x
    have ht := F_bound hT (div_nonneg (conv_box hb x).1 hB.le)
    refine ⟨(hj.box x).1.trans (step_lower hT hB hj hb x), ?_⟩
    unfold step
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hj.box x).2) ht.2.2]
  have hc : Integrable (conv μ b) μ :=
    Integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hb.int hb.int
  have hci : (∫ x, conv μ b x ∂μ) = (∫ x, b x ∂μ)^2 := by
    rw [sq]
    exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hb.int hb.int
  have hdom : step μ T B J b ≤ fun x => J x + (m T / B) * conv μ b x := by
    intro x
    have ht := F_bound hT (div_nonneg (conv_box hb x).1 hB.le)
    refine add_le_add_left ((mul_le_of_le_one_left ht.1 (by linarith [(hj.box x).1] :
      1-J x ≤ 1)).trans (ht.2.1.trans (le_of_eq ?_))) _
    ring
  have hi := hj.int.add (hc.const_mul (m T / B))
  have hs : Integrable (step μ T B J b) μ := by
    apply hi.mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hu x).1]
    exact hdom x
  refine ⟨hmeas,hu,hs,(integral_mono hs hi hdom).trans ?_⟩
  change (∫ x, J x + (m T/B)*conv μ b x ∂μ) ≤ B
  rw [integral_add hj.int (hc.const_mul _), integral_const_mul, hci]
  apply le_trans _ hbudget
  have hh : 0 ≤ ∫ x, b x ∂μ := integral_nonneg (fun x => (hb.box _).1)
  have ht := pow_le_pow_left₀ hh hb.mass 2
  apply add_le_add_left
  apply le_trans (mul_le_mul_of_nonneg_left ht (div_nonneg hp hB.le))
  exact le_of_eq (by field_simp; ring)

omit [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddRightInvariant] in
theorem limit_good {u : ℕ → G → ℝ} (hB : 0 < B) (hu : ∀ n, Good μ B (u n))
    (hm : Monotone u) :
    Good μ B (fun x => ⨆ n, u n x) := by
  let v := fun x => ⨆ n, u n x
  have hv : Measurable v := Measurable.iSup (fun n => (hu n).meas)
  have hbd : ∀ x, BddAbove (range (fun n => u n x)) := by
    intro x
    exact ⟨1,by rintro _ ⟨n,rfl⟩; exact ((hu n).box x).2⟩
  have he : ∀ x, v x ∈ Icc 0 1 := fun x =>
    ⟨((hu 0).box x).1.trans (le_ciSup (hbd x) 0),ciSup_le fun n => ((hu n).box x).2⟩
  have hnn : ∀ᵐ x ∂μ, 0 ≤ v x := Eventually.of_forall fun x => (he x).1
  have hm' : Monotone (fun n x => ENNReal.ofReal (u n x)) :=
    fun _ _ h x => ENNReal.ofReal_le_ofReal (hm h x)
  have ht : ∀ x, ENNReal.ofReal (v x) = ⨆ n, ENNReal.ofReal (u n x) := by
    intro x
    have hl : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
      tendsto_atTop_ciSup (fun _ _ h => hm h x) (hbd x)
    exact tendsto_nhds_unique (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl)
      (tendsto_atTop_iSup (fun i j h => hm' h x))
  have hle : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≤ ENNReal.ofReal B := by
    simp_rw [ht]
    rw [lintegral_iSup (fun n => (hu n).meas.ennreal_ofReal) hm']
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hu n).int
      (Eventually.of_forall fun x => ((hu n).box x).1)]
    exact ENNReal.ofReal_le_ofReal (hu n).mass
  have hi : Integrable v μ := ⟨hv.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hle
  exact ⟨hv,he,hi,(ENNReal.ofReal_le_ofReal_iff hB.le).mp hle⟩

/-- The least budget-feasible solution in the order interval [J,1]. -/
theorem fixed_point (hT : 0 < T) (hB : 0 < B) (hj : Good μ B J)
    (hbudget : (∫ x, J x ∂μ) + m T * B ≤ B) :
    ∃ b : G → ℝ, Good μ B b ∧ J ≤ b ∧ b = step μ T B J b ∧
      ∀ c, Good μ B c → J ≤ c → c = step μ T B J c → b ≤ c := by
  let u := fun n : ℕ => (step μ T B J)^[n] J
  have h0 : u 0 = J := rfl
  have hs : ∀ n, u (n+1) = step μ T B J (u n) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have hu : ∀ n, Good μ B (u n) := by
    intro n
    induction n with
    | zero => exact hj
    | succ n ih => rw [hs]; exact step_good hT hB hj hbudget ih
  have hm : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => rw [hs]; exact step_lower hT hB hj hj
    | succ n ih =>
      have hh := step_mono hT hB hj (hu n) (hu (n+1)) ih
      rwa [← hs n, ← hs (n+1)] at hh
  let v := fun x => ⨆ n, u n x
  have hv : Good μ B v := limit_good hB hu hm
  have hbd : ∀ x, BddAbove (range (fun n => u n x)) := by
    intro x
    exact ⟨1,by rintro _ ⟨n,rfl⟩; exact ((hu n).box x).2⟩
  have hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    fun x => tendsto_atTop_ciSup (fun _ _ h => hm h x) (hbd x)
  refine ⟨v,hv,fun x => le_ciSup (hbd x) 0,?_,?_⟩
  · funext x
    have hc : Tendsto (fun n => conv μ (u n) x) atTop (𝓝 (conv μ v x)) := by
      apply tendsto_integral_of_dominated_convergence (F:=fun n y => u n y * u n (x-y))
        (f:=fun y => v y * v (x-y)) v
        (fun n => (slice_int (hu n) x).aestronglyMeasurable) hv.int
      · intro n
        filter_upwards with y
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ((hu n).box y).1 ((hu n).box (x-y)).1)]
        exact (mul_le_of_le_one_right ((hu n).box y).1 ((hu n).box _).2).trans
          (le_ciSup (hbd y) n)
      · exact Eventually.of_forall fun y => (hl y).mul (hl (x-y))
    have hf := (F_cont hT (div_nonneg (conv_box hv x).1 hB.le)).tendsto.comp (hc.div_const B)
    have hr : Tendsto (fun n => step μ T B J (u n) x) atTop (𝓝 (step μ T B J v x)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hf)
    simp_rw [← hs] at hr
    exact tendsto_nhds_unique ((hl x).comp (tendsto_add_atTop_nat 1)) hr
  · intro c hc hjc he
    have hle : ∀ n, u n ≤ c := by
      intro n
      induction n with
      | zero => exact hjc
      | succ n ih =>
        rw [hs]
        exact (step_mono hT hB hj (hu n) hc ih).trans_eq he.symm
    intro x
    exact ciSup_le fun n => hle n x

/-- At T = log 8 the analytic budget works in every dimension. -/
theorem dimension_free_budget (hj : Measurable J) (hbox : ∀ x, J x ∈ Icc 0 1)
    (hint : Integrable J μ) (hpos : 0 < ∫ x, J x ∂μ) :
    ∃ B : ℝ, 0 < B ∧ 52536/100000 < H (log 8) * ((∫ x, J x ∂μ)/B) ∧
      ∃ b : G → ℝ, Good μ B b ∧ J ≤ b ∧ b = step μ (log 8) B J b := by
  have hT := log_pos (by norm_num : (1:ℝ) < 8)
  have hlt : 0 < 1 - m (log 8) := by
    by_contra! h
    linarith [numeric,mul_nonpos_of_nonneg_of_nonpos (Hpos hT).le h]
  let B := (∫ x, J x ∂μ)/(1 - m (log 8))
  have hB : 0 < B := div_pos hpos hlt
  have he : B * (1-m (log 8)) = (∫ x, J x ∂μ) := div_mul_cancel₀ _ hlt.ne'
  have hv : (∫ x, J x ∂μ) ≤ B := by nlinarith [m_nonneg hT]
  have hg : Good μ B J := ⟨hj,hbox,hint,hv⟩
  obtain ⟨b,hb,hjb,hfix,_⟩ := fixed_point hT hB hg (by linarith)
  refine ⟨B,hB,?_,b,hb,hjb,hfix⟩
  rw [show (∫ x, J x ∂μ)/B = 1 - m (log 8) by rw [div_eq_iff hB.ne']; linarith]
  exact numeric

#print axioms Hpos
#print axioms submultiplicative
#print axioms two_falls_short
#print axioms numeric
#print axioms cont_surv
#print axioms mean
#print axioms residual_le
#print axioms residual_deriv
#print axioms A_bound
#print axioms A_pos
#print axioms D_ge
#print axioms F_bound
#print axioms F_mono
#print axioms D_cont
#print axioms F_cont
#print axioms m_nonneg
#print axioms mgf
#print axioms conv_meas
#print axioms slice_int
#print axioms conv_box
#print axioms conv_mono
#print axioms step_lower
#print axioms step_mono
#print axioms step_good
#print axioms limit_good
#print axioms fixed_point
#print axioms dimension_free_budget
end Paper3.Ghost
