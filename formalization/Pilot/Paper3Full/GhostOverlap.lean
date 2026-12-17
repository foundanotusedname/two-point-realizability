import Pilot.Paper3.GhostLower
import Pilot.Paper3Full.ModelOptimum
import Pilot.Paper3Full.BallSlice

/-! Paper 3, inverse equation with overlap. The same iteration treats
finite time and H = 1. All inequalities for kernels are pointwise. -/
open MeasureTheory Real Set Filter Paper3.Ghost
open scoped Topology
noncomputable section
namespace Paper3.GhostOverlap
set_option maxHeartbeats 1500000
variable {h z : ℝ}

def response (h z : ℝ) : ℝ := if h = 1 then z/2 else F (-log (1-h)) z

theorem time_pos (hh : h ∈ Ioc (0:ℝ) 1) (hne : h ≠ 1) : 0 < -log (1-h) :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr (lt_of_le_of_ne hh.2 hne)) (sub_lt_self _ hh.1))

theorem mean_eq (hh : h < 1) : ModelOptimum.m h = m (-log (1-h)) := by
  unfold ModelOptimum.m m H
  rw [neg_neg,Real.exp_log (sub_pos.mpr hh),sub_sub_cancel,sub_eq_add_neg (3/2:ℝ)]

theorem endpoint : ModelOptimum.m 1 = 1/2 := by norm_num [ModelOptimum.m]

theorem slope_nonneg (hh : h ∈ Ioc (0:ℝ) 1) : 0 ≤ ModelOptimum.m h := by
  rcases hh.2.eq_or_lt with e|lt
  · rw [e,endpoint]; norm_num
  rw [mean_eq lt]
  exact m_nonneg (time_pos hh lt.ne)

theorem response_bound (hh : h ∈ Ioc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ response h z ∧ response h z ≤ ModelOptimum.m h * z ∧ response h z ≤ 1 := by
  by_cases e : h = 1
  · rw [e,endpoint,response,if_pos rfl]
    exact ⟨by linarith [hz.1],by linarith,by linarith [hz.2]⟩
  rw [response,if_neg e,mean_eq (lt_of_le_of_ne hh.2 e)]
  exact F_bound (time_pos hh e) hz.1

theorem response_mono (hh : h ∈ Ioc (0:ℝ) 1) : MonotoneOn (response h) (Ici 0) := by
  intro x hx y hy hxy
  by_cases e : h = 1
  · simp only [response,e,if_true]
    exact div_le_div_of_nonneg_right hxy (by norm_num)
  simp only [response,if_neg e]
  exact F_mono (time_pos hh e) hx hy hxy

theorem response_cont (hh : h ∈ Ioc (0:ℝ) 1) (hz : 0 ≤ z) : ContinuousAt (response h) z := by
  by_cases e : h = 1
  · rw [show response h = fun t : ℝ => t / 2 by funext t; simp [response,e]]
    fun_prop
  rw [show response h = F (-log (1-h)) by funext t; simp [response,e]]
  exact F_cont (time_pos hh e) hz

theorem response_meas (h : ℝ) : Measurable (response h) := by
  by_cases e : h = 1
  · rw [show response h = fun t : ℝ => t / 2 by funext t; simp [response,e]]
    fun_prop
  rw [show response h = F (-log (1-h)) by funext t; simp [response,e]]
  unfold F
  exact measurable_const.sub (measurable_const.div (D_cont _).measurable)

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
variable {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
variable {B r : ℝ} {b c J : G → ℝ}

def gain (μ : Measure G) (J : G → ℝ) := ∫ x, J x * conv μ J x ∂μ

def overlap (μ : Measure G) (J : G → ℝ) := gain μ J / (∫ x, J x ∂μ)^2

def update (μ : Measure G) (h B : ℝ) (J b : G → ℝ) (x : G) :=
  J x + (1-J x) * response h (conv μ b x / B)

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem ratio_mem (hB : 0 < B) (hb : Good μ B b) (x : G) : conv μ b x / B ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (conv_box hb x).1 hB.le,(div_le_one hB).mpr (conv_box hb x).2⟩

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem update_lower (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hj : Good μ B J) (hb : Good μ B b) :
    J ≤ update μ h B J b := by
  intro x
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hj.box x).2)
    (response_bound hh (ratio_mem hB hb x)).1)

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem update_mono (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hj : Good μ B J)
    (hb : Good μ B b) (k : Good μ B c) (hk : b ≤ c) :
    update μ h B J b ≤ update μ h B J c := by
  intro x
  have h1 : 0 ≤ conv μ b x/B := div_nonneg (conv_box hb x).1 hB.le
  have h2 : 0 ≤ conv μ c x/B := div_nonneg (conv_box k x).1 hB.le
  exact add_le_add_left (mul_le_mul_of_nonneg_left (response_mono hh h1 h2
    (div_le_div_of_nonneg_right (conv_mono hb k hk x) hB.le)) (sub_nonneg.mpr (hj.box _).2)) _

theorem conv_integrable (hb : Good μ B b) : Integrable (conv μ b) μ :=
  Integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hb.int hb.int

theorem conv_mass (hb : Good μ B b) : (∫ x, conv μ b x ∂μ) = (∫ x, b x ∂μ)^2 := by
  rw [sq]
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hb.int hb.int

theorem inside_integrable (hj : Good μ B J) (hb : Good μ B b) :
    Integrable (fun x => J x * conv μ b x) μ := by
  apply (conv_integrable hb).mono' (hj.meas.mul (conv_meas hb)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hj.box x).1 (conv_box hb x).1)]
  exact mul_le_of_le_one_left (conv_box hb x).1 (hj.box x).2

theorem outside_integrable (hj : Good μ B J) (hb : Good μ B b) :
    Integrable (fun x => (1-J x) * conv μ b x) μ := by
  simp_rw [sub_mul,one_mul]
  exact (conv_integrable hb).sub (inside_integrable hj hb)

theorem outside_mass (hj : Good μ B J) (hb : Good μ B b) (hle : J ≤ b) :
    (∫ x, (1-J x) * conv μ b x ∂μ) ≤ (∫ x, b x ∂μ)^2 - gain μ J := by
  simp_rw [sub_mul,one_mul]
  rw [integral_sub (conv_integrable hb) (inside_integrable hj hb),conv_mass hb]
  exact sub_le_sub_left (integral_mono (inside_integrable hj hj) (inside_integrable hj hb)
    (fun x => mul_le_mul_of_nonneg_left (conv_mono hj hb hle x) (hj.box x).1)) _

/-- The first inequality of eq:mass, without assuming the budget. -/
theorem update_mass (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hj : Good μ B J)
    (hb : Good μ B b) (hle : J ≤ b) :
    Measurable (update μ h B J b) ∧ (∀ x, update μ h B J b x ∈ Icc 0 1) ∧
    Integrable (update μ h B J b) μ ∧
    (∫ x, update μ h B J b x ∂μ) ≤ (∫ x, J x ∂μ) +
      (ModelOptimum.m h / B) * ((∫ x, b x ∂μ)^2 - gain μ J) := by
  have hmeas : Measurable (update μ h B J b) := hj.meas.add ((measurable_const.sub hj.meas).mul
    ((response_meas h).comp ((conv_meas hb).div_const B)))
  have hu : ∀ x, update μ h B J b x ∈ Icc 0 1 := by
    intro x
    have ht := response_bound hh (ratio_mem hB hb x)
    refine ⟨(hj.box x).1.trans (update_lower hh hB hj hb x), ?_⟩
    unfold update
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr (hj.box x).2) ht.2.2]
  have hdom : update μ h B J b ≤ fun x => J x + (ModelOptimum.m h/B) * ((1-J x) * conv μ b x) := by
    intro x
    have ht := response_bound hh (ratio_mem hB hb x)
    apply add_le_add_left
    exact (mul_le_mul_of_nonneg_left ht.2.1 (sub_nonneg.mpr (hj.box x).2)).trans_eq (by ring)
  have hc := outside_integrable hj hb
  have hi := hj.int.add (hc.const_mul (ModelOptimum.m h/B))
  have hs : Integrable (update μ h B J b) μ := by
    apply hi.mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hu x).1]
    exact hdom x
  refine ⟨hmeas,hu,hs,(integral_mono hs hi hdom).trans ?_⟩
  change (∫ x, J x + (ModelOptimum.m h/B) * ((1-J x) * conv μ b x) ∂μ) ≤ _
  rw [integral_add hj.int (hc.const_mul _),integral_const_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (outside_mass hj hb hle)
    (div_nonneg (slope_nonneg hh) hB.le)) _

theorem update_good (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hj : Good μ B J)
    (hbudget : (∫ x, J x ∂μ) + ModelOptimum.m h / B * (B^2 - gain μ J) ≤ B)
    (hb : Good μ B b) (hle : J ≤ b) : Good μ B (update μ h B J b) := by
  obtain ⟨hm,hx,hi,hs⟩ := update_mass hh hB hj hb hle
  have hnn : 0 ≤ ∫ x, b x ∂μ := integral_nonneg (fun x => (hb.box _).1)
  refine ⟨hm,hx,hi,hs.trans (le_trans ?_ hbudget)⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (pow_le_pow_left₀ hnn hb.mass 2) _) (div_nonneg (slope_nonneg hh) hB.le)) _

theorem least (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hj : Good μ B J)
    (hbudget : (∫ x, J x ∂μ) + ModelOptimum.m h / B * (B^2 - gain μ J) ≤ B) :
    ∃ b : G → ℝ, Good μ B b ∧ J ≤ b ∧ b = update μ h B J b ∧
      ∀ c, Good μ B c → J ≤ c → c = update μ h B J c → b ≤ c := by
  let u := fun n : ℕ => (update μ h B J)^[n] J
  have h0 : u 0 = J := rfl
  have hs : ∀ n, u (n+1) = update μ h B J (u n) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have hu0 : ∀ n, Good μ B (u n) ∧ J ≤ u n := by
    intro n
    induction n with
    | zero => exact ⟨hj,le_rfl⟩
    | succ n ih =>
      rw [hs]
      exact ⟨update_good hh hB hj hbudget ih.1 ih.2,update_lower hh hB hj ih.1⟩
  have hu := fun n => (hu0 n).1
  have hm : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => rw [hs]; exact update_lower hh hB hj hj
    | succ n ih =>
      have hh := update_mono hh hB hj (hu n) (hu (n+1)) ih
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
    have hf := (response_cont hh (div_nonneg (conv_box hv x).1 hB.le)).tendsto.comp (hc.div_const B)
    have hr : Tendsto (fun n => update μ h B J (u n) x) atTop (𝓝 (update μ h B J v x)) :=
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
        exact (update_mono hh hB hj (hu n) hc ih).trans_eq he.symm
    intro x
    exact ciSup_le fun n => hle n x

theorem budget_algebra {V A m r : ℝ} (hv : 0 < V) (hr : 0 < r) :
    V + m / (V/r) * ((V/r)^2 - A * V^2) = (V/r) * (r + m*(1-A*r^2)) := by
  field_simp
  ring

/-- Eq:budget at the published scale B = V/r. -/
theorem fixed_point (hh : h ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hm : Measurable J) (hx : ∀ x, J x ∈ Icc 0 1) (hi : Integrable J μ)
    (hv : 0 < ∫ x, J x ∂μ)
    (hbudget : r + ModelOptimum.m h * (1-overlap μ J*r^2) ≤ 1) :
    let B := (∫ x, J x ∂μ)/r
    ∃ b : G → ℝ, Good μ B b ∧ J ≤ b ∧ b = update μ h B J b ∧
      ∀ c, Good μ B c → J ≤ c → c = update μ h B J c → b ≤ c := by
  let V := ∫ x, J x ∂μ
  have hB := div_pos hv hr.1
  have hj : Good μ (V/r) J := ⟨hm,hx,hi,(le_div_iff₀ hr.1).mpr (mul_le_of_le_one_right hv.le hr.2)⟩
  apply least hh hB hj
  have hg : gain μ J = overlap μ J * V^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')).symm
  rw [hg,budget_algebra hv hr.1]
  exact mul_le_of_le_one_right hB.le hbudget

open Metric
open Paper3.BallSlice (E V)

def unitKernel (d : ℕ) := (BallSlice.B d).indicator (fun _ => (1 : ℝ))

theorem unit_meas (d : ℕ) : Measurable (unitKernel d) :=
  measurable_const.indicator measurableSet_closedBall

theorem unit_box (d : ℕ) (x : E d) : unitKernel d x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ BallSlice.B d <;> simp [unitKernel,hx]

theorem unit_integrable (d : ℕ) : Integrable (unitKernel d) := by
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  exact integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)

theorem unit_mass (d : ℕ) : (∫ x, unitKernel d x) = V d :=
  integral_indicator_one measurableSet_closedBall

theorem law_average (d : ℕ) (f : E d → ℝ) :
    (∫ x, f x ∂BallSlice.law d) = (V d)⁻¹ * ∫ x, unitKernel d x * f x := by
  have he : (fun x => unitKernel d x * f x) = (BallSlice.B d).indicator f := by
    funext x
    by_cases hx : x ∈ BallSlice.B d <;> simp [unitKernel,hx]
  rw [he,integral_indicator (show MeasurableSet (BallSlice.B d) from measurableSet_closedBall),
    BallSlice.law,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rfl

theorem overlap_law (d : ℕ) : overlap volume (unitKernel d) =
    ((BallSlice.law d).prod (BallSlice.law d)).real {p | dist p.1 p.2 ≤ 1} := by
  let S := {p : E d × E d | dist p.1 p.2 ≤ 1}
  have hs : MeasurableSet S := measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  let g := S.indicator (fun _ => (1:ℝ))
  let l := BallSlice.law d
  have hi : Integrable g (l.prod l) := (integrable_const _).indicator hs
  have he : (l.prod l).real S = ∫ p, g p ∂l.prod l := (integral_indicator_one hs).symm
  have hp (x : E d) : (∫ y, g (x,y) ∂l) = (V d)⁻¹ * conv volume (unitKernel d) x := by
    have hg : (fun y => g (x,y)) = fun y => unitKernel d (x-y) := by
      funext y
      simp [g,S,unitKernel,BallSlice.B,indicator,mem_closedBall,dist_zero_right,dist_eq_norm]
    rw [hg]
    exact law_average d (fun y => unitKernel d (x-y))
  change _ = (l.prod l).real S
  rw [he,integral_prod g hi]
  simp_rw [hp]
  rw [integral_const_mul,law_average d (conv volume (unitKernel d))]
  change overlap volume (unitKernel d) = (V d)⁻¹ * ((V d)⁻¹ * gain volume (unitKernel d))
  rw [overlap,unit_mass,div_eq_mul_inv,sq,mul_inv]
  ring

theorem overlap_unit (d : ℕ) (hd : 0 < d) : overlap volume (unitKernel d) = 1 - Paper3.FPS.q d :=
  (overlap_law d).trans (BallSlice.overlap_eq d hd)

variable {d : ℕ} {u : E d → ℝ}

theorem unit_isometry (e : E d ≃ₗᵢ[ℝ] E d) (x : E d) : unitKernel d (e x) = unitKernel d x := by
  simp [unitKernel,BallSlice.B,indicator,mem_closedBall,dist_zero_right]

theorem conv_isometry (e : E d ≃ₗᵢ[ℝ] E d) (u : E d → ℝ) (x : E d) :
    conv volume (u ∘ e) x = conv volume u (e x) := by
  have h := e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y => u y * u (e x - y))
  simpa only [conv,Function.comp_apply,map_sub] using h

/-- A least solution on the ball is smaller than each of its orthogonal images. -/
theorem compare_rotated (hu : Good volume B u) (hju : unitKernel d ≤ u)
    (he : u = update volume h B (unitKernel d) u)
    (hl : ∀ c, Good volume B c → unitKernel d ≤ c →
      c = update volume h B (unitKernel d) c → u ≤ c) (e : E d ≃ₗᵢ[ℝ] E d) : u ≤ u ∘ e := by
  apply hl
  · refine ⟨hu.meas.comp e.continuous.measurable,fun x => hu.box (e x),
      (e.measurePreserving.integrable_comp hu.int.aestronglyMeasurable).mpr hu.int,?_⟩
    exact (e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding u).trans_le hu.mass
  · intro x
    exact (unit_isometry e x).symm.trans_le (hju (e x))
  · funext x
    have ht := congrFun he (e x)
    unfold update at ht ⊢
    rw [unit_isometry] at ht
    rw [conv_isometry]
    exact ht

theorem radial (hu : Good volume B u) (hju : unitKernel d ≤ u)
    (he : u = update volume h B (unitKernel d) u)
    (hl : ∀ c, Good volume B c → unitKernel d ≤ c →
      c = update volume h B (unitKernel d) c → u ≤ c) (x y : E d) (hxy : ‖x‖ = ‖y‖) : u x = u y := by
  have ht (v w : E d) (hw : ‖v‖ = ‖w‖) : u v ≤ u w := by
    let e := (Submodule.span ℝ {v-w})ᗮ.reflection
    have hev : e v = w := Submodule.reflection_sub hw
    exact (compare_rotated hu hju he hl e v).trans_eq (congrArg u hev)
  exact le_antisymm (ht x y hxy) (ht y x hxy.symm)

/-- The Euclidean kernel in eq:fixed, with the actual ball probability from the
slicing argument. Pointwise radiality and minimality hold simultaneously. -/
theorem ball_fixed_point (d : ℕ) (hd : 0 < d) (hh : h ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hbudget : r + ModelOptimum.m h * (1-(1-Paper3.FPS.q d)*r^2) ≤ 1) :
    ∃ u : E d → ℝ, Good volume (V d/r) u ∧ unitKernel d ≤ u ∧
      u = update volume h (V d/r) (unitKernel d) u ∧
      (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧ (∀ x, u (-x) = u x) ∧
      ∀ c, Good volume (V d/r) c → unitKernel d ≤ c →
        c = update volume h (V d/r) (unitKernel d) c → u ≤ c := by
  rw [← overlap_unit d hd] at hbudget
  have ht := fixed_point hh hr (unit_meas d) (unit_box d) (unit_integrable d)
    (by rw [unit_mass]; exact BallSlice.V_pos d) hbudget
  rw [unit_mass] at ht
  obtain ⟨u,hu,hju,he,hl⟩ := ht
  have hrad := radial hu hju he hl
  exact ⟨u,hu,hju,he,hrad,fun x => hrad (-x) x (norm_neg _),hl⟩

#print axioms response
#print axioms time_pos
#print axioms mean_eq
#print axioms endpoint
#print axioms slope_nonneg
#print axioms response_bound
#print axioms response_mono
#print axioms response_cont
#print axioms response_meas
#print axioms gain
#print axioms overlap
#print axioms update
#print axioms ratio_mem
#print axioms update_lower
#print axioms update_mono
#print axioms conv_integrable
#print axioms conv_mass
#print axioms inside_integrable
#print axioms outside_integrable
#print axioms outside_mass
#print axioms update_mass
#print axioms update_good
#print axioms least
#print axioms budget_algebra
#print axioms fixed_point
#print axioms unitKernel
#print axioms unit_meas
#print axioms unit_box
#print axioms unit_integrable
#print axioms unit_mass
#print axioms law_average
#print axioms overlap_law
#print axioms overlap_unit
#print axioms unit_isometry
#print axioms conv_isometry
#print axioms compare_rotated
#print axioms radial
#print axioms ball_fixed_point
end Paper3.GhostOverlap
end
