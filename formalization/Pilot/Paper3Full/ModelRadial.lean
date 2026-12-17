import Pilot.Paper3Full.ModelDominated

/-! Radial monotonicity of the iterated least solution. We first place both
arguments on the same ray, then pair points by reflection about their midpoint. -/
open MeasureTheory Set Filter Paper3.Ghost Paper3.GhostOverlap Paper3.ModelDominated
open Paper3.BallSlice (E)
open scoped InnerProductSpace Topology
noncomputable section
namespace Paper3.ModelRadial
set_option maxHeartbeats 1500000
variable {d : ℕ} {h B : ℝ} {b c : E d → ℝ}

def Decreasing (b : E d → ℝ) : Prop := ∀ x y, ‖x‖ ≤ ‖y‖ → b y ≤ b x

theorem Decreasing.equal (hb : Decreasing b) {x y : E d} (he : ‖x‖ = ‖y‖) : b x = b y :=
  le_antisymm (hb y x he.ge) (hb x y he.le)

theorem ray_sign {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (y z : E d) :
    (‖a • y - z‖ ≤ ‖y - z‖ ∧ ‖z‖ ≤ ‖a • y + y - z‖) ∨
    (‖y - z‖ ≤ ‖a • y - z‖ ∧ ‖a • y + y - z‖ ≤ ‖z‖) := by
  let u := (1+a)*‖y‖^2 - 2*⟪y,z⟫_ℝ
  have h1 : ‖y-z‖^2 - ‖a • y-z‖^2 = (1-a)*u := by
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,
      real_inner_smul_left]
    unfold u
    ring
  have h2 : ‖a • y+y-z‖^2 - ‖z‖^2 = (1+a)*u := by
    rw [show a • y + y = (1+a) • y by rw [add_smul,one_smul,add_comm],
      norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+a),
      real_inner_smul_left]
    unfold u
    ring
  rcases le_total 0 u with hu | hu
  · left
    constructor
    · nlinarith only [h1,mul_nonneg (sub_nonneg.mpr ha'.le) hu,norm_nonneg (a • y-z),norm_nonneg (y-z)]
    · nlinarith only [h2,mul_nonneg (by linarith : 0 ≤ 1+a) hu,norm_nonneg z,norm_nonneg (a • y+y-z)]
  · right
    constructor
    · nlinarith only [h1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha'.le) hu,
        norm_nonneg (a • y-z),norm_nonneg (y-z)]
    · nlinarith only [h2,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1+a) hu,
        norm_nonneg z,norm_nonneg (a • y+y-z)]

theorem paired (hb : Decreasing b) (hc : Decreasing c) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (y z : E d) :
    b z * c (y-z) + b (a • y+y-z) * c (y-(a • y+y-z)) ≤
    b z * c (a • y-z) + b (a • y+y-z) * c (a • y-(a • y+y-z)) := by
  have he (x w : E d) : c (x-(x+w-z)) = c (w-z) := by
    apply hc.equal
    rw [show x-(x+w-z) = -(w-z) by abel,norm_neg]
  rw [he,show y-(a • y+y-z) = y-(y+a • y-z) by abel,he]
  rcases ray_sign ha ha' y z with hp | hp
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (hb _ _ hp.2)) (sub_nonneg.mpr (hc _ _ hp.1))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (hb _ _ hp.2)) (sub_nonneg.mpr (hc _ _ hp.1))]

theorem mirror_integral (w : E d) (f : E d → ℝ) (hf : Integrable f) :
    (∫ z, f z + f (w-z)) = 2 * ∫ z, f z := by
  have hp : MeasurePreserving (fun z : E d => w-z) volume volume := by
    have hn : MeasurePreserving (fun z : E d => -z) volume volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left volume w).comp hn
  have hi : Integrable (fun z => f (w-z)) := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : (∫ z, f (w-z)) = ∫ z, f z := by
    have hmap : AEStronglyMeasurable f (volume.map (fun z : E d => w-z)) := by
      rw [hp.map_eq]
      exact hf.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hmap,hp.map_eq]
  rw [integral_add hf hi,he,two_mul]

theorem mirror_int (w : E d) {f : E d → ℝ} (hf : Integrable f) :
    Integrable (fun z => f z + f (w-z)) := by
  have hp : MeasurePreserving (fun z : E d => w-z) volume volume := by
    have hn : MeasurePreserving (fun z : E d => -z) volume volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left volume w).comp hn
  exact hf.add ((hp.integrable_comp hf.aestronglyMeasurable).mpr hf)

/-- The two factors may be different. In particular one can be the indicator
of a ball, as needed when replacing a factor by a centered ball. -/
theorem mixed_slice_int {D : ℝ} (hb : Good volume B b) (hc : Good volume D c) (x : E d) :
    Integrable (fun z => b z * c (x-z)) := by
  have hm : Measurable (fun z => b z * c (x-z)) :=
    hb.meas.mul (hc.meas.comp (measurable_const.sub measurable_id))
  apply hb.int.mono' hm.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb.box _).1 (hc.box _).1)]
  exact mul_le_of_le_one_right (hb.box _).1 (hc.box _).2

theorem mixed_ray_of_slice (hi : ∀ x, Integrable (fun z => b z * c (x-z)))
    (hd : Decreasing b) (he : Decreasing c) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (y : E d) :
    (∫ z, b z * c (y-z)) ≤ ∫ z, b z * c (a • y-z) := by
  let w := a • y+y
  have hh := integral_mono (mirror_int w (hi y))
    (mirror_int w (hi (a • y))) (fun z => paired hd he ha ha' y z)
  rw [mirror_integral w _ (hi y),
    mirror_integral w _ (hi (a • y))] at hh
  exact le_of_mul_le_mul_left hh (by norm_num : (0:ℝ) < 2)

theorem mixed_equal (hd : Decreasing b) (he : Decreasing c) {x y : E d} (hxy : ‖x‖ = ‖y‖) :
    (∫ z, b z * c (x-z)) = ∫ z, b z * c (y-z) := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have hex : e x = y := Submodule.reflection_sub hxy
  have hb : b ∘ e = b := funext fun z => hd.equal (e.norm_map z)
  have hc : c ∘ e = c := funext fun z => he.equal (e.norm_map z)
  have h : (∫ z, (b ∘ e) z * (c ∘ e) (x-z)) = ∫ z, b z * c (e x-z) := by
    simpa only [Function.comp_apply,map_sub] using
      e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z => b z * c (e x - z))
  rwa [hb,hc,hex] at h

theorem mixed_decreasing_of_slice (hi : ∀ x, Integrable (fun z => b z * c (x-z)))
    (hd : Decreasing b) (he : Decreasing c) : Decreasing (fun x => ∫ z, b z * c (x-z)) := by
  intro x y hxy
  rcases hxy.eq_or_lt with h | ht
  · exact (mixed_equal hd he h).ge
  have hy := (norm_nonneg x).trans_lt ht
  let a := ‖x‖ / ‖y‖
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hy.le
  have ha' : a < 1 := (div_lt_one hy).mpr ht
  have h : ‖a • y‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,div_mul_cancel₀ _ hy.ne']
  exact (mixed_ray_of_slice hi hd he ha ha' y).trans_eq (mixed_equal hd he h)

theorem mixed_ray {D : ℝ} (hb : Good volume B b) (hc : Good volume D c)
    (hd : Decreasing b) (he : Decreasing c) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (y : E d) :
    (∫ z, b z * c (y-z)) ≤ ∫ z, b z * c (a • y-z) :=
  mixed_ray_of_slice (mixed_slice_int hb hc) hd he ha ha' y

theorem mixed_decreasing {D : ℝ} (hb : Good volume B b) (hc : Good volume D c)
    (hd : Decreasing b) (he : Decreasing c) : Decreasing (fun x => ∫ z, b z * c (x-z)) :=
  mixed_decreasing_of_slice (mixed_slice_int hb hc) hd he

theorem conv_ray (hb : Good volume B b) (hd : Decreasing b) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a < 1) (y : E d) : conv volume b y ≤ conv volume b (a • y) :=
  mixed_ray hb hb hd hd ha ha' y

theorem conv_equal (hd : Decreasing b) {x y : E d} (hxy : ‖x‖ = ‖y‖) :
    conv volume b x = conv volume b y := mixed_equal hd hd hxy

theorem conv_decreasing (hb : Good volume B b) (hd : Decreasing b) : Decreasing (conv volume b) :=
  mixed_decreasing hb hb hd hd

/-- A decreasing radial weight is bounded by its value at the origin. -/
theorem weight_integrable {w : E d → ℝ} (hb : Good volume B b) (hw : Decreasing w)
    (hm : Measurable w) (hn : ∀ x, 0 ≤ w x) : Integrable (fun x => b x * w x) := by
  apply (hb.int.mul_const (w 0)).mono' (hb.meas.mul hm).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb.box x).1 (hn x))]
  exact mul_le_mul_of_nonneg_left (hw 0 x (by simp)) (hb.box x).1

/-- Under a decreasing radial weight, one may replace b by any c of at least
its mass that dominates b in the central ball and is smaller outside. -/
theorem fill {D : ℝ} {w : E d → ℝ} (hb : Good volume B b) (hc : Good volume D c)
    (hmass : (∫ x, b x) ≤ ∫ x, c x) (hw : Decreasing w) (hm : Measurable w)
    (hn : ∀ x, 0 ≤ w x) (z : E d) (hin : ∀ x, ‖x‖ ≤ ‖z‖ → b x ≤ c x)
    (hout : ∀ x, ‖z‖ < ‖x‖ → c x ≤ b x) : (∫ x, b x * w x) ≤ ∫ x, c x * w x := by
  have ib := weight_integrable hb hw hm hn
  have ic := weight_integrable hc hw hm hn
  have hp : ∀ x, b x * w x - b x * w z ≤ c x * w x - c x * w z := by
    intro x
    rw [← mul_sub,← mul_sub]
    rcases le_or_gt ‖x‖ ‖z‖ with h|h
    · exact mul_le_mul_of_nonneg_right (hin x h) (sub_nonneg.mpr (hw x z h))
    · exact mul_le_mul_of_nonpos_right (hout x h) (sub_nonpos.mpr (hw z x h.le))
  have hi := integral_mono (ib.sub (hb.int.mul_const (w z))) (ic.sub (hc.int.mul_const (w z))) hp
  change (∫ x, b x * w x - b x * w z) ≤ ∫ x, c x * w x - c x * w z at hi
  rw [integral_sub ib (hb.int.mul_const _),integral_sub ic (hc.int.mul_const _),
    integral_mul_const,integral_mul_const] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right hmass (hn z)]

/-- Exchange the first and second factors of the trilinear form. The last
factor is even. The weight is allowed to exceed one, as for an autocorrelation. -/
theorem transfer {D : ℝ} {w : E d → ℝ} (hb : Good volume B b) (hc : Good volume D c)
    (he : Decreasing c) (hm : Measurable w) (hi : Integrable w) (hn : ∀ x, 0 ≤ w x) :
    (∫ x, w x * ∫ y, b y * c (x-y)) = ∫ y, b y * ∫ x, w x * c (y-x) := by
  have hint : Integrable (Function.uncurry (fun x y => w x * (b y * c (x-y))))
      (volume.prod volume) := by
    have hm' : Measurable (Function.uncurry (fun x y => w x * (b y * c (x-y)))) :=
      (hm.comp measurable_fst).mul ((hb.meas.comp measurable_snd).mul
        (hc.meas.comp (measurable_fst.sub measurable_snd)))
    apply (hi.mul_prod hb.int).mono' hm'.aestronglyMeasurable
    filter_upwards with p
    change ‖w p.1 * (b p.2 * c (p.1-p.2))‖ ≤ w p.1 * b p.2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (mul_nonneg (hb.box _).1 (hc.box _).1))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hb.box _).1 (hc.box _).2) (hn _)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
  change w x * (b y * c (x-y)) = b y * (w x * c (y-x))
  rw [he.equal (norm_sub_rev x y),mul_left_comm]

theorem mixed_comm (b c : E d → ℝ) (x : E d) :
    (∫ z, b z * c (x-z)) = ∫ z, c z * b (x-z) := by
  have hn : MeasurePreserving (fun z : E d => -z) volume volume :=
    (LinearIsometryEquiv.neg ℝ).measurePreserving
  letI : (volume : Measure (E d)).IsNegInvariant := ⟨hn.map_eq⟩
  rw [← integral_sub_left_eq_self (fun y => b y * c (x-y)) volume x]
  simp only [sub_sub_self,mul_comm]

/-- Concentrating just the first factor increases the weighted integral. -/
theorem fill_one {D F : ℝ} {w f : E d → ℝ} (hb : Good volume B b) (hc : Good volume D c)
    (hmass : (∫ x, b x) ≤ ∫ x, c x) (hw : Decreasing w) (hm : Measurable w)
    (hi : Integrable w) (hn : ∀ x, 0 ≤ w x) (z : E d) (hin : ∀ x, ‖x‖ ≤ ‖z‖ → b x ≤ c x)
    (hout : ∀ x, ‖z‖ < ‖x‖ → c x ≤ b x) (hf : Good volume F f) (hfd : Decreasing f) :
    (∫ x, w x * ∫ y, b y * f (x-y)) ≤ ∫ x, w x * ∫ y, c y * f (x-y) := by
  rw [transfer hb hf hfd hm hi hn,transfer hc hf hfd hm hi hn]
  have hslice (x : E d) : Integrable (fun y => w y * f (x-y)) := by
    have hm' : Measurable (fun y => w y * f (x-y)) :=
      hm.mul (hf.meas.comp (measurable_const.sub measurable_id))
    apply hi.mono' hm'.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (hf.box _).1)]
    exact mul_le_of_le_one_right (hn _) (hf.box _).2
  have ha : StronglyMeasurable (Function.uncurry (fun x y => w y * f (x-y))) := by
    apply Measurable.stronglyMeasurable
    exact (hm.comp measurable_snd).mul (hf.meas.comp (measurable_fst.sub measurable_snd))
  exact fill hb hc hmass (mixed_decreasing_of_slice hslice hw hfd)
    ha.integral_prod_right.measurable (fun _ => integral_nonneg fun _ => mul_nonneg (hn _) (hf.box _).1)
    z hin hout

/-- Both replacements in the filling argument. This works for the least
solution, without requiring rearrangement of the original blocking rule. -/
theorem fill_both {D : ℝ} {w : E d → ℝ} (hb : Good volume B b) (hc : Good volume D c)
    (hbd : Decreasing b) (hcd : Decreasing c) (hmass : (∫ x, b x) ≤ ∫ x, c x)
    (hw : Decreasing w) (hm : Measurable w) (hi : Integrable w) (hn : ∀ x, 0 ≤ w x)
    (z : E d) (hin : ∀ x, ‖x‖ ≤ ‖z‖ → b x ≤ c x) (hout : ∀ x, ‖z‖ < ‖x‖ → c x ≤ b x) :
    (∫ x, w x * conv volume b x) ≤ ∫ x, w x * conv volume c x := by
  have h := fill_one hb hc hmass hw hm hi hn z hin hout hb hbd
  simp_rw [mixed_comm c b] at h
  exact h.trans (fill_one hb hc hmass hw hm hi hn z hin hout hc hcd)

/-- The same comparison applied to each autocorrelation yields the energy
bound used in the geometric error estimate. -/
theorem fill_energy {D : ℝ} (hb : Good volume B b) (hc : Good volume D c)
    (hbd : Decreasing b) (hcd : Decreasing c) (hmass : (∫ x, b x) ≤ ∫ x, c x)
    (z : E d) (hin : ∀ x, ‖x‖ ≤ ‖z‖ → b x ≤ c x) (hout : ∀ x, ‖z‖ < ‖x‖ → c x ≤ b x) :
    (∫ x, (conv volume b x)^2) ≤ ∫ x, (conv volume c x)^2 := by
  have h := fill_both hb hc hbd hcd hmass (conv_decreasing hb hbd) (conv_meas hb)
    (conv_integrable hb) (fun x => (conv_box hb x).1) z hin hout
  have h' := fill_both hb hc hbd hcd hmass (conv_decreasing hc hcd) (conv_meas hc)
    (conv_integrable hc) (fun x => (conv_box hc x).1) z hin hout
  simp_rw [mul_comm (conv volume b _) (conv volume c _)] at h
  simpa only [sq] using h.trans h'

theorem unit_decreasing (d : ℕ) : Decreasing (unitKernel d) := by
  classical
  intro x y hxy
  by_cases hy : y ∈ BallSlice.B d
  · have hx : x ∈ BallSlice.B d := by
      simp only [BallSlice.B,Metric.mem_closedBall,dist_zero_right] at hy ⊢
      exact hxy.trans hy
    simp [unitKernel,hy,hx]
  · rw [unitKernel,indicator_of_not_mem hy]
    exact (unit_box d x).1

/-- Packing the same mass in a centered ball controls both integrals in the
model theorem. The particular dilation realizing the ball is immaterial. -/
theorem ball_comparison {D R : ℝ} (hd : 0 < d) (hb : Good volume B b) (hbd : Decreasing b)
    (hc : Good volume D c) (hball : c = (Metric.closedBall (0 : E d) R).indicator (fun _ => (1:ℝ)))
    (hr : 0 ≤ R) (hjc : unitKernel d ≤ c) (hmass : (∫ x, b x) ≤ ∫ x, c x) :
    (∫ x, unitKernel d x * conv volume b x) ≤ gain volume c ∧
    (∫ x, (conv volume b x)^2) ≤ ∫ x, (conv volume c x)^2 := by
  let z : E d := EuclideanSpace.single ⟨0,hd⟩ R
  have hz : ‖z‖ = R := by simp [z,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_nonneg hr]
  have hin (x : E d) (hx : ‖x‖ ≤ ‖z‖) : b x ≤ c x := by
    rw [hz] at hx
    simpa [hball,Metric.mem_closedBall,dist_zero_right,hx] using (hb.box x).2
  have hout (x : E d) (hx : ‖z‖ < ‖x‖) : c x ≤ b x := by
    rw [hz] at hx
    simpa [hball,Metric.mem_closedBall,dist_zero_right,not_le.mpr hx] using (hb.box x).1
  have hcd : Decreasing c := by
    intro x y hxy
    by_cases hy : ‖y‖ ≤ R
    · simp [hball,Metric.mem_closedBall,dist_zero_right,hy,hxy.trans hy]
    · calc
        c y = 0 := by simp [hball,Metric.mem_closedBall,dist_zero_right,hy]
        _ ≤ c x := (hc.box x).1
  refine ⟨?_,fill_energy hb hc hbd hcd hmass z hin hout⟩
  have hu := unit_good hc (Eventually.of_forall hjc)
  refine (fill_both hb hc hbd hcd hmass (unit_decreasing d) (unit_meas d) (unit_integrable d)
    (fun x => (unit_box d x).1) z hin hout).trans ?_
  exact integral_mono (inside_integrable hu hc) (inside_integrable hc hc) fun x =>
    mul_le_mul_of_nonneg_right (hjc x) (conv_box hc x).1

theorem update_decreasing (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hd : Decreasing b) : Decreasing (update volume h B (unitKernel d) b) := by
  intro x y hxy
  have h1 := ratio_mem hB hb x
  have h2 := ratio_mem hB hb y
  have hr := response_mono hh h2.1 h1.1
    (div_le_div_of_nonneg_right (conv_decreasing hb hd x y hxy) hB.le)
  have hj := unit_decreasing d x y hxy
  unfold update
  nlinarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (unit_box d y).2),
    mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr (response_bound hh h1).2.2)]

theorem kernel_decreasing (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hp : Passes d h B) (n : ℕ) :
    Decreasing (kernel d h B n) := by
  induction n with
  | zero => exact unit_decreasing d
  | succ n ih => rw [kernel_succ]; exact update_decreasing hh hB (iterate_good hh hB hp n).1 ih

theorem sup_decreasing (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hp : Passes d h B) :
    Decreasing (fun x => ⨆ n, kernel d h B n x) := by
  intro x y hxy
  have hbd : BddAbove (range (fun n => kernel d h B n x)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact ((iterate_good hh hB hp n).1.box x).2
  exact ciSup_le fun n => (kernel_decreasing hh hB hp n x y hxy).trans (le_ciSup hbd n)

/-- A countably certified budget yields a radial nonincreasing solution.
The proof uses the actual supremum, so radiality holds at every radius. -/
theorem sup_fixed (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hp : Passes d h B) :
    let v := fun x => ⨆ n, kernel d h B n x
    Good volume B v ∧ unitKernel d ≤ v ∧ v = update volume h B (unitKernel d) v := by
  let u := kernel d h B
  have hu : ∀ n, Good volume B (u n) := fun n => (iterate_good hh hB hp n).1
  have hj : Good volume B (unitKernel d) := hu 0
  have hs : ∀ n, u (n+1) = update volume h B (unitKernel d) (u n) := kernel_succ
  have hm : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => rw [hs]; exact update_lower hh hB hj hj
    | succ n ih =>
      have hh := update_mono hh hB hj (hu n) (hu (n+1)) ih
      rwa [← hs n, ← hs (n+1)] at hh
  let v := fun x => ⨆ n, u n x
  have hv : Good volume B v := limit_good hB hu hm
  have hbd : ∀ x, BddAbove (range (fun n => u n x)) := by
    intro x
    exact ⟨1,by rintro _ ⟨n,rfl⟩; exact ((hu n).box x).2⟩
  have hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    fun x => tendsto_atTop_ciSup (fun _ _ h => hm h x) (hbd x)
  have hjv : unitKernel d ≤ v := fun x => le_ciSup (hbd x) 0
  have he : v = update volume h B (unitKernel d) v := by
    funext x
    have hc : Tendsto (fun n => conv volume (u n) x) atTop (𝓝 (conv volume v x)) := by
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
    have hr : Tendsto (fun n => update volume h B (unitKernel d) (u n) x) atTop (𝓝 (update volume h B (unitKernel d) v x)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hf)
    simp_rw [← hs] at hr
    exact tendsto_nhds_unique ((hl x).comp (tendsto_add_atTop_nat 1)) hr
  exact ⟨hv,hjv,he⟩

theorem least_eq_sup (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hj : unitKernel d ≤ b) (he : b = update volume h B (unitKernel d) b)
    (hl : ∀ c, Good volume B c → unitKernel d ≤ c → c = update volume h B (unitKernel d) c → b ≤ c) :
    b = fun x => ⨆ n, kernel d h B n x := by
  have hp := passes_of_dominated hh hB hb (Eventually.of_forall hj) (Eventually.of_forall he.ge)
  obtain ⟨hv,hjv,hev⟩ := sup_fixed hh hB hp
  have h0 : Good volume B (unitKernel d) := (iterate_good hh hB hp 0).1
  have hu : ∀ n, kernel d h B n ≤ b := by
    intro n
    induction n with
    | zero => exact hj
    | succ n ih =>
      rw [kernel_succ]
      exact (update_mono hh hB h0 (iterate_good hh hB hp n).1 hb ih).trans_eq he.symm
  exact le_antisymm (hl _ hv hjv hev) (fun x => ciSup_le fun n => hu n x)

theorem least_decreasing (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 < B) (hb : Good volume B b)
    (hj : unitKernel d ≤ b) (he : b = update volume h B (unitKernel d) b)
    (hl : ∀ c, Good volume B c → unitKernel d ≤ c → c = update volume h B (unitKernel d) c → b ≤ c) :
    Decreasing b := by
  have hp := passes_of_dominated hh hB hb (Eventually.of_forall hj) (Eventually.of_forall he.ge)
  rw [least_eq_sup hh hB hb hj he hl]
  exact sup_decreasing hh hB hp

#print axioms Decreasing
#print axioms sup_fixed
#print axioms least_eq_sup
#print axioms least_decreasing
#print axioms Decreasing.equal
#print axioms ray_sign
#print axioms paired
#print axioms mirror_integral
#print axioms mirror_int
#print axioms mixed_ray_of_slice
#print axioms mixed_decreasing_of_slice
#print axioms transfer
#print axioms mixed_comm
#print axioms fill_one
#print axioms fill_both
#print axioms fill_energy
#print axioms mixed_slice_int
#print axioms mixed_ray
#print axioms mixed_equal
#print axioms mixed_decreasing
#print axioms weight_integrable
#print axioms fill
#print axioms conv_ray
#print axioms conv_equal
#print axioms conv_decreasing
#print axioms ball_comparison
#print axioms unit_decreasing
#print axioms update_decreasing
#print axioms kernel_decreasing
#print axioms sup_decreasing
end Paper3.ModelRadial
end
