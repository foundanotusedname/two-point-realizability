import Pilot.Paper3Full.Construction
import Pilot.Paper3Full.FiniteWindow

/-! The one-dimensional upper certificate for the same supremum as the construction.
Both moments are transported from the random counting measure, including the
intersection correction on arbitrary overlapping bounded Borel rectangles. -/
open MeasureTheory Set Paper3.Line Paper3.PoissonMarked Paper3.BallSlice
open Paper3.PointProcessLine Paper3.Construction
open scoped ENNReal Classical
noncomputable section
namespace Paper3.LineBridge
set_option maxHeartbeats 1200000

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ}
  {Z : Ω → Measure (E 1)}

def coord : E 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

theorem coord_volume (A : Set ℝ) (hA : MeasurableSet A) :
    volume (coord ⁻¹' A) = volume A := by
  rw [← Measure.map_apply coord.continuous.measurable hA, coord.measurePreserving.map_eq]

theorem unit_volume : V 1 = 2 := by
  have he : B 1 = coord ⁻¹' Metric.closedBall (0:ℝ) 1 := by
    ext x
    simp [B, Metric.mem_closedBall, dist_zero_right]
  rw [V, measureReal_def, he, coord_volume _ Metric.isClosed_closedBall.measurableSet,
    Real.closedBall_eq_Icc, Real.volume_Icc]
  norm_num

def onLine (Z : Ω → Measure (E 1)) (z : Ω) : Measure ℝ := (Z z).map coord

omit [MeasurableSpace Ω] in
theorem line_eval (Z : Ω → Measure (E 1)) (z : Ω) {A : Set ℝ} (ha : MeasurableSet A) :
    onLine Z z A = Z z (coord ⁻¹' A) := Measure.map_apply coord.continuous.measurable ha

theorem line_measurable (h : IsStep P Z ρ) (A : Set ℝ) (ha : MeasurableSet A) :
    Measurable (fun z => onLine Z z A) := by
  simp_rw [line_eval Z _ ha]
  exact (Measure.measurable_coe (ha.preimage coord.continuous.measurable)).comp h.measurable

theorem line_simple (h : IsStep P Z ρ) : ∀ᵐ z ∂P, SimpleCounting (onLine Z z) := by
  filter_upwards [h.simple, h.locallyFinite] with z hs hl
  obtain ⟨S,_,he⟩ := hs
  constructor
  · intro A ha hb
    have ht : Z z (coord ⁻¹' A) < ⊤ :=
      (coord.isometry.antilipschitz.isBounded_preimage hb).measure_lt_top
    rw [line_eval Z z ha]
    rw [he, Measure.restrict_apply (ha.preimage coord.continuous.measurable)] at ht ⊢
    exact ⟨_, Measure.count_apply_finite _ (Measure.count_apply_lt_top.mp ht)⟩
  · intro x
    rw [line_eval Z z (measurableSet_singleton x),he]
    have hpre : coord ⁻¹' {x} = {coord.symm x} := by
      ext y
      exact coord.toEquiv.apply_eq_iff_eq_symm_apply
    rw [hpre]
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact (measure_mono inter_subset_left).trans_eq (Measure.count_singleton _)

theorem line_stationary (h : IsStep P Z ρ) : Stationary P (onLine Z) := by
  intro n A ha t
  let obs : Measure (E 1) → Fin n → ℝ≥0∞ := fun μ i => μ (coord ⁻¹' A i)
  have hm : Measurable obs := measurable_pi_lambda _ (fun i =>
    Measure.measurable_coe ((ha i).preimage coord.continuous.measurable))
  let shift : E 1 → E 1 := fun x => coord.symm t + x
  have ht : Measurable shift := measurable_const.add measurable_id
  have hz : Measurable (fun z => (Z z).map shift) := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simp_rw [Measure.map_apply ht hD]
    exact (Measure.measurable_coe (hD.preimage ht)).comp h.measurable
  have eq := congrArg (Measure.map obs) (h.stationary (coord.symm t)).symm
  rw [Measure.map_map hm h.measurable, Measure.map_map hm hz] at eq
  convert eq using 2
  · funext z i
    exact line_eval Z z (ha i)
  · funext z i
    change onLine Z z _ = ((Z z).map shift) (coord ⁻¹' A i)
    have hpre : MeasurableSet ((fun u : ℝ => u+t) ⁻¹' A i) :=
      (ha i).preimage (measurable_id.add_const t)
    rw [line_eval Z z hpre,
      Measure.map_apply ht ((ha i).preimage coord.continuous.measurable)]
    congr 1
    ext x
    simp [shift,add_comm]

theorem mean_real {f : Ω → ℝ≥0∞} {c : ℝ≥0∞} (hm : AEMeasurable f P)
    (he : (∫⁻ z, f z ∂P) = c) (hc : c < ⊤) :
    HasMean P (fun z => (f z).toReal) c.toReal := by
  have hf := (he.trans_lt hc).ne
  exact ⟨integrable_toReal_of_lintegral_ne_top hm hf,
    (integral_toReal hm (ae_lt_top' hm hf)).trans (congrArg ENNReal.toReal he)⟩

theorem first_rect (h : IsStep P Z ρ) (A : Set ℝ) (ha : MeasurableSet A)
    (hb : Bornology.IsBounded A) :
    HasMean P (fun z => (onLine Z z).real A) (ρ * volume.real A) := by
  have he : (∫⁻ z, onLine Z z A ∂P) = volume A * ENNReal.ofReal ρ := by
    simp_rw [line_eval Z _ ha]
    rw [h.first _ (ha.preimage coord.continuous.measurable), coord_volume _ ha]
  have hh := mean_real (line_measurable h A ha).aemeasurable he
    (ENNReal.mul_lt_top hb.measure_lt_top ENNReal.ofReal_lt_top)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h.positive.le, mul_comm] at hh
  exact hh

def test (A B : Set ℝ) (x y : E 1) : ℝ≥0∞ :=
  (A ×ˢ B).indicator 1 (coord x, coord y)

theorem test_measurable {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Measurable (Function.uncurry (test A B)) := by
  have hm : Measurable ((A ×ˢ B).indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (ha.prod hb)
  exact hm.comp ((coord.continuous.measurable.comp measurable_fst).prodMk
    (coord.continuous.measurable.comp measurable_snd))

/-- A sample of a simple counting measure has unit mass at almost every point.
Adding these diagonal masses recovers the ordinary product of counts. -/
theorem add_diagonal {μ : Measure (E 1)} {S : Set (E 1)} (hs : S.Countable)
    (he : μ = Measure.count.restrict S) {A B : Set ℝ} (ha : MeasurableSet A)
    (hb : MeasurableSet B) :
    factorialTwo μ (test A B) + μ (coord ⁻¹' (A ∩ B)) =
      μ (coord ⁻¹' A) * μ (coord ⁻¹' B) := by
  let C := coord ⁻¹' A
  let D := coord ⁻¹' B
  have hc : MeasurableSet C := ha.preimage coord.continuous.measurable
  have hd : MeasurableSet D := hb.preimage coord.continuous.measurable
  have hmass : ∀ᵐ x ∂μ, μ {x} = 1 := by
    rw [he]
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hx), Measure.count_singleton]
  change factorialTwo μ (test A B) + μ (C ∩ D) = μ C * μ D
  unfold factorialTwo
  rw [← lintegral_indicator_one (μ := μ) (hc.inter hd),
    ← lintegral_add_right _ (show Measurable ((C ∩ D).indicator (1 : E 1 → ℝ≥0∞)) from
      measurable_const.indicator (hc.inter hd))]
  calc
    _ = ∫⁻ x, C.indicator (fun _ => μ D) x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hmass] with x hx
      by_cases hxc : x ∈ C
      · have hxa : coord x ∈ A := hxc
        refine Eq.trans (b := μ (D \ {x}) + (C ∩ D).indicator (1 : E 1 → ℝ≥0∞) x) ?_ ?_
        · apply congrArg (fun t => t + (C ∩ D).indicator (1 : E 1 → ℝ≥0∞) x)
          rw [← lintegral_indicator_one (μ := μ) (hd.diff (measurableSet_singleton x))]
          apply lintegral_congr
          intro y
          by_cases hxy : x = y
          · subst y
            simp
          · simp [test, Set.indicator, D, hxa, hxy, Ne.symm hxy]
        rw [indicator_of_mem hxc]
        have hsplit := measure_diff_add_inter D (measurableSet_singleton x) (μ := μ)
        by_cases hxd : x ∈ D
        · rw [indicator_of_mem (show x ∈ C ∩ D from ⟨hxc,hxd⟩), Pi.one_apply]
          rw [inter_eq_right.mpr (singleton_subset_iff.mpr hxd), hx] at hsplit
          exact hsplit
        · rw [indicator_of_not_mem (show x ∉ C ∩ D from fun h => hxd h.2)]
          have hempty : D ∩ {x} = ∅ := by
            apply eq_empty_of_forall_not_mem
            rintro y ⟨hy,hxy⟩
            rw [mem_singleton_iff] at hxy
            exact hxd (hxy ▸ hy)
          rw [hempty, measure_empty] at hsplit
          exact hsplit
      · have hxa : coord x ∉ A := hxc
        rw [indicator_of_not_mem hxc,
          indicator_of_not_mem (show x ∉ C ∩ D from fun h => hxc h.1)]
        simp [test, Set.indicator, hxa]
    _ = _ := by rw [lintegral_indicator hc, setLIntegral_const, mul_comm]

def far : Set (ℝ × ℝ) := {p | 1 < |p.1 - p.2|}

theorem far_measurable : MeasurableSet far :=
  measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).abs

theorem area_eq (A B : Set ℝ) :
    integralRect A B step = ((volume.prod volume) (far ∩ (A ×ˢ B))).toReal := by
  have hs : step = far.indicator (1 : ℝ × ℝ → ℝ) := by
    funext p
    simp [step, far, Set.indicator]
  rw [integralRect, hs, integral_indicator_one far_measurable, measureReal_def,
    Measure.restrict_apply far_measurable]

theorem volume_change (f : ℝ → ℝ≥0∞) : (∫⁻ x : E 1, f (coord x)) = ∫⁻ t, f t := by
  let e : E 1 ≃ᵐ ℝ := coord.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving e volume volume := coord.measurePreserving
  exact (hp.lintegral_map_equiv f e).symm

theorem pair_volume {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) (ρ : ℝ) :
    (∫⁻ x, ∫⁻ y, test A B x y * (if ‖x-y‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2))) =
      (volume.prod volume) (far ∩ (A ×ˢ B)) * ENNReal.ofReal (ρ^2) := by
  let D := far ∩ (A ×ˢ B)
  have hd : MeasurableSet D := far_measurable.inter (ha.prod hb)
  let f : ℝ × ℝ → ℝ≥0∞ := D.indicator 1
  have hm : Measurable f := measurable_const.indicator hd
  have hp : ∀ x y : E 1,
      test A B x y * (if ‖x-y‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2)) =
        f (coord x,coord y) * ENNReal.ofReal (ρ^2) := by
    intro x y
    have hn : ‖x-y‖ = |coord x - coord y| := by
      rw [← Real.norm_eq_abs, ← map_sub, coord.norm_map]
    rw [hn]
    by_cases hxy : |coord x - coord y| ≤ 1
    · simp [f, D, far, hxy, not_lt.mpr hxy, Set.indicator]
    · simp [f, D, far, hxy, lt_of_not_ge hxy, test, Set.indicator]
  have hprod : (∫⁻ p, f p * ENNReal.ofReal (ρ^2) ∂(volume.prod volume)) =
      (volume.prod volume) D * ENNReal.ofReal (ρ^2) := by
    rw [lintegral_mul_const _ hm, show f = D.indicator 1 from rfl, lintegral_indicator_one hd]
  rw [lintegral_prod _ (hm.mul measurable_const).aemeasurable] at hprod
  simp_rw [hp]
  rw [← hprod, ← volume_change (fun t => ∫⁻ s, f (t,s) * ENNReal.ofReal (ρ^2))]
  exact lintegral_congr (fun x => volume_change (fun t => f (coord x,t) * ENNReal.ofReal (ρ^2)))

theorem second_rect (h : IsStep P Z ρ) (A B : Set ℝ) (ha : MeasurableSet A)
    (hb : MeasurableSet B) (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B) :
    HasMean P (fun z => (onLine Z z).real A * (onLine Z z).real B - (onLine Z z).real (A ∩ B))
      (ρ^2 * integralRect A B step) := by
  obtain ⟨hm,he⟩ := h.second (test A B) (test_measurable ha hb)
  rw [pair_volume ha hb] at he
  have hf : (volume.prod volume) (far ∩ (A ×ˢ B)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top ba.measure_lt_top bb.measure_lt_top
  have hh := mean_real hm he (ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ρ), mul_comm, ← area_eq] at hh
  have hfun : (fun z => (factorialTwo (Z z) (test A B)).toReal) =ᵐ[P]
      fun z => (onLine Z z).real A * (onLine Z z).real B - (onLine Z z).real (A ∩ B) := by
    filter_upwards [h.simple,h.locallyFinite] with z hs hl
    obtain ⟨S,hS,heq⟩ := hs
    have hadd := add_diagonal hS heq ha hb
    have htop : Z z (coord ⁻¹' A) * Z z (coord ⁻¹' B) < ⊤ := ENNReal.mul_lt_top
      (coord.isometry.antilipschitz.isBounded_preimage ba).measure_lt_top
      (coord.isometry.antilipschitz.isBounded_preimage bb).measure_lt_top
    have hf1 := (le_self_add.trans_lt (hadd.trans_lt htop)).ne
    have hf2 := (le_add_self.trans_lt (hadd.trans_lt htop)).ne
    have hr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hf1 hf2, ENNReal.toReal_mul] at hr
    simp only [measureReal_def, line_eval Z z ha, line_eval Z z hb, line_eval Z z (ha.inter hb)]
    exact eq_sub_of_add_eq hr
  exact ⟨hh.1.congr hfun,(integral_congr_ae hfun.symm).trans hh.2⟩

theorem rect_moments (h : IsStep P Z ρ) : RectMoments P (onLine Z) ρ :=
  ⟨first_rect h, second_rect h⟩

theorem to_line (h : Realizable 1 ρ) : ρ ∈ realizable := by
  obtain ⟨Ω,m,P,hP,Z,h⟩ := h
  exact ⟨h.positive,Ω,m,P,hP,onLine Z,line_measurable h,line_simple h,
    line_stationary h,rect_moments h⟩

theorem strength_bound {η : ℝ} (h : η ∈ strengths 1) :
    η ≤ 1-delta_star ∧ η < 99649766639245 / 10^14 := by
  obtain ⟨ρ,hr,rfl⟩ := h
  rw [unit_volume]
  have hu := (uniform_obstruction (to_line hr)).1
  exact ⟨by linarith,by linarith [line_bounds.2.2.2]⟩

theorem strengths_nonempty : (strengths 1).Nonempty := by
  obtain ⟨_,_,Z,hP,hZ,_⟩ := root_realization (d:=1) (H:=1) (by decide) ⟨zero_lt_one,le_rfl⟩
  exact ⟨_,_,⟨_,_,_,hP,Z,hZ⟩,rfl⟩

/-- The upper certificate and the constructive lower bound refer to a single
supremum over all stationary simple processes, on arbitrary probability spaces. -/
theorem etaStar_one :
    etaStar 1 / 2 ≤ (1-delta_star)/2 ∧ (1-delta_star)/2 < 498248833196225 / 10^15 ∧
    etaStar 1 ≤ 1-delta_star ∧ 1-delta_star < 99649766639245 / 10^14 := by
  have hu : etaStar 1 ≤ 1-delta_star :=
    csSup_le strengths_nonempty (fun _ h => (strength_bound h).1)
  exact ⟨div_le_div_of_nonneg_right hu (by norm_num),line_bounds.2.1,hu,line_bounds.2.2.2⟩

#print axioms coord
#print axioms coord_volume
#print axioms unit_volume
#print axioms onLine
#print axioms line_eval
#print axioms line_measurable
#print axioms line_simple
#print axioms line_stationary
#print axioms mean_real
#print axioms first_rect
#print axioms test
#print axioms test_measurable
#print axioms add_diagonal
#print axioms far
#print axioms far_measurable
#print axioms area_eq
#print axioms volume_change
#print axioms pair_volume
#print axioms second_rect
#print axioms rect_moments
#print axioms to_line
#print axioms strength_bound
#print axioms strengths_nonempty
#print axioms etaStar_one
end Paper3.LineBridge
end
