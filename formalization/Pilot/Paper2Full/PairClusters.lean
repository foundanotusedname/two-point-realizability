import Pilot.Paper2Full.RepulsiveRealization

/-! Paper 2, Interior, doublet component. Each slot of the Poisson table
is a center with a displacement. It contributes two atoms to physical space.
The displacement measure includes the rate of centers. -/
open MeasureTheory Set Paper3.PoissonSimple Paper3.PoissonMarked
open Paper3.PoissonSweep Paper3.PoissonSlotSum Paper3.PoissonSample
open scoped ENNReal Classical
noncomputable section
namespace Paper2.PairProcess.Cluster
set_option maxHeartbeats 1200000
variable {d : ℕ}
abbrev Mark (d : ℕ) := Space d × Space d
abbrev centers (σ : Measure (Space d)) := (volume : Measure (Space d)).prod σ

def L (a : Mark d) := a.1
def R (a : Mark d) := a.1+a.2

theorem measL : Measurable (L (d:=d)) := measurable_fst
theorem measR : Measurable (R (d:=d)) := measurable_fst.add measurable_snd

def both (f : Space d → ℝ≥0∞) (a : Mark d) := f (L a) + f (R a)
def doublet (w : Space d → Space d → ℝ≥0∞) (a : Mark d) := w (L a) (R a) + w (R a) (L a)
def across (w : Space d → Space d → ℝ≥0∞) (a b : Mark d) :=
  both (w (L a)) b + both (w (R a)) b

def cloud (ω : Table (Mark d)) : Measure (Space d) :=
  Measure.sum (fun s : Slot ω => Measure.dirac (L (point ω s)) + Measure.dirac (R (point ω s)))

theorem cloud_integral (ω : Table (Mark d)) (f : Space d → ℝ≥0∞) :
    (∫⁻ x, f x ∂cloud ω) = ∑' s : Slot ω, both f (point ω s) := by
  unfold cloud
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro s
  rw [lintegral_add_measure,lintegral_dirac,lintegral_dirac]
  rfl

theorem cloud_apply (ω : Table (Mark d)) {A : Set (Space d)} (ha : MeasurableSet A) :
    cloud ω A = ∑' s : Slot ω, both (A.indicator (fun _ => 1)) (point ω s) := by
  rw [← cloud_integral,lintegral_indicator ha,setLIntegral_one]

theorem measBoth {f : Space d → ℝ≥0∞} (hf : Measurable f) : Measurable (both f) :=
  (hf.comp measL).add (hf.comp measR)

theorem measCloud : Measurable (cloud (d:=d)) := by
  apply Measure.measurable_of_measurable_coe
  intro A ha
  simp_rw [cloud_apply _ ha]
  exact slot_measurable (measBoth (measurable_const.indicator ha))

variable {w : Space d → Space d → ℝ≥0∞}

theorem measDoublet (hw : Measurable (Function.uncurry w)) : Measurable (doublet w) :=
  (hw.comp (measL.prodMk measR)).add (hw.comp (measR.prodMk measL))

theorem measAcross (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (across w)) := by
  have hl : Measurable (fun a : Mark d × Mark d => L a.1) := measL.comp measurable_fst
  have hr : Measurable (fun a : Mark d × Mark d => R a.1) := measR.comp measurable_fst
  have hl' : Measurable (fun a : Mark d × Mark d => L a.2) := measL.comp measurable_snd
  have hr' : Measurable (fun a : Mark d × Mark d => R a.2) := measR.comp measurable_snd
  exact ((hw.comp (hl.prodMk hl')).add (hw.comp (hl.prodMk hr'))).add
    ((hw.comp (hr.prodMk hl')).add (hw.comp (hr.prodMk hr')))

def Separate (ω : Table (Mark d)) : Prop :=
  (∀ s, L (point ω s) ≠ R (point ω s)) ∧
  (∀ s t, s ≠ t → L (point ω s) ≠ L (point ω t) ∧ L (point ω s) ≠ R (point ω t) ∧
    R (point ω s) ≠ L (point ω t) ∧ R (point ω s) ≠ R (point ω t))

/-- Ordered pairs from the same slot and from distinct slots are disjoint.
All sums and integrals may be infinite. -/
theorem cloud_factorial {ω : Table (Mark d)} (hs : Separate ω) (w : Space d → Space d → ℝ≥0∞) :
    factorialTwo (cloud ω) w = (∑' s : Slot ω, doublet w (point ω s)) +
      ∑' s : Slot ω, ∑' t : Slot ω, if s = t then 0 else across w (point ω s) (point ω t) := by
  unfold factorialTwo
  rw [cloud_integral,← ENNReal.tsum_add]
  apply tsum_congr
  intro s
  simp only [both]
  rw [cloud_integral,cloud_integral,← ENNReal.tsum_add]
  have he : doublet w (point ω s) = ∑' t : Slot ω, if s = t then doublet w (point ω s) else 0 := by
    rw [tsum_eq_single s]
    · rw [if_pos rfl]
    · intro t ht
      rw [if_neg ht.symm]
  rw [he,← ENNReal.tsum_add]
  apply tsum_congr
  intro t
  by_cases h : s = t
  · subst t
    simp [both,doublet,hs.1 s,(hs.1 s).symm]
  · obtain ⟨h1,h2,h3,h4⟩ := hs.2 s t h
    simp [both,across,h,h1,h2,h3,h4]

variable (σ : Measure (Space d)) [IsFiniteMeasure σ]

theorem both_mass {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, both f a ∂centers σ) = (∫⁻ x, f x) * (σ univ + σ univ) := by
  rw [lintegral_prod_symm _ (measBoth hf).aemeasurable]
  have ht (y : Space d) : (∫⁻ x, both f (x,y)) = (∫⁻ x, f x) + ∫⁻ x, f x := by
    change (∫⁻ x, f x + f (x+y)) = _
    rw [lintegral_add_left hf,(measurePreserving_add_right volume y).lintegral_comp hf]
  simp_rw [ht]
  rw [lintegral_const,add_mul,mul_add]

theorem cloud_mean {A : Set (Space d)} (ha : MeasurableSet A) :
    (∫⁻ ω, cloud ω A ∂processLaw (centers σ)) = volume A * (σ univ + σ univ) := by
  simp_rw [cloud_apply _ ha]
  have hf : Measurable (A.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator ha
  rw [slot_first_moment _ (measBoth hf),both_mass σ hf,lintegral_indicator ha,setLIntegral_one]

theorem cloud_local : ∀ᵐ ω ∂processLaw (centers σ), IsLocallyFiniteMeasure (cloud ω) := by
  have hall : ∀ᵐ ω ∂processLaw (centers σ), ∀ n : ℕ,
      cloud ω (Metric.closedBall 0 (n:ℝ)) < ∞ := by
    apply ae_all_iff.mpr
    intro n
    apply ae_lt_top ((Measure.measurable_coe measurableSet_closedBall).comp measCloud)
    change (∫⁻ ω, cloud ω (Metric.closedBall 0 (n:ℝ)) ∂processLaw (centers σ)) ≠ ∞
    rw [cloud_mean σ measurableSet_closedBall]
    exact ENNReal.mul_ne_top (isCompact_closedBall (0:Space d) (n:ℝ)).measure_lt_top.ne
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
  filter_upwards [hall] with ω hω
  refine ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩⟩
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Space d)).mp
    (Metric.isBounded_ball (x:=x) (r:=1))
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hω n)

theorem across_mass (hw : Measurable (Function.uncurry w)) :
    (∫⁻ a, ∫⁻ b, across w a b ∂centers σ ∂centers σ) =
      (∫⁻ x, ∫⁻ y, w x y) * (σ univ + σ univ)^2 := by
  let f := fun x => ∫⁻ y, w x y
  have hf : Measurable f := hw.lintegral_prod_right'
  have hx (x : Space d) : Measurable (w x) := hw.comp (measurable_const.prodMk measurable_id)
  have he (a : Mark d) : (∫⁻ b, across w a b ∂centers σ) = both f a * (σ univ + σ univ) := by
    unfold across
    rw [lintegral_add_left (measBoth (hx _)),both_mass σ (hx _),both_mass σ (hx _)]
    exact (add_mul _ _ _).symm
  simp_rw [he]
  rw [lintegral_mul_const _ (measBoth hf),both_mass σ hf,sq,← mul_assoc]

theorem endpoint_null (hd : 0 < d) (x : Space d) :
    centers σ (L ⁻¹' {x}) = 0 ∧ centers σ (R ⁻¹' {x}) = 0 := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hx := measurableSet_singleton x
  have hf : Measurable (({x} : Set (Space d)).indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator hx
  have h := both_mass σ hf
  rw [lintegral_indicator hx,setLIntegral_one,measure_singleton,zero_mul] at h
  unfold both at h
  have hL : Measurable (fun a : Mark d => ({x} : Set (Space d)).indicator (fun _ => (1:ℝ≥0∞)) (L a)) := hf.comp measL
  rw [lintegral_add_left hL] at h
  have ha := measL hx
  have hb := measR hx
  change (∫⁻ a, (L ⁻¹' {x}).indicator (fun _ => (1:ℝ≥0∞)) a ∂centers σ) +
      (∫⁻ a, (R ⁻¹' {x}).indicator (fun _ => (1:ℝ≥0∞)) a ∂centers σ) = 0 at h
  rwa [lintegral_indicator ha,lintegral_indicator hb,setLIntegral_one,setLIntegral_one,
    add_eq_zero] at h

theorem no_cross {g k : Mark d → Space d} (hg : Measurable g) (hk : Measurable k)
    (hnull : ∀ x, centers σ (k ⁻¹' {x}) = 0) :
    ∀ᵐ ω ∂processLaw (centers σ), ∀ s t : Slot ω, s ≠ t → g (point ω s) ≠ k (point ω t) := by
  let A := {p : Mark d × Mark d | g p.1 = k p.2}
  have hm : MeasurableSet A := measurableSet_eq_fun (hg.comp measurable_fst) (hk.comp measurable_snd)
  have hn (a : Mark d) : centers σ (Prod.mk a ⁻¹' A) = 0 := by
    rw [show Prod.mk a ⁻¹' A = k ⁻¹' {g a} by ext b; simp [A,eq_comm]]
    exact hnull _
  filter_upwards [ae_no_pairs _ hm hn] with ω h s t hst
  exact fun he => pair_zero_point h hst he

theorem ae_separate (hd : 0 < d) (hσ : σ {0} = 0) :
    ∀ᵐ ω ∂processLaw (centers σ), Separate ω := by
  let A : Set (Mark d) := univ ×ˢ {0}
  have ha : MeasurableSet A := MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton _)
  have h0 : centers σ A = 0 := by rw [show A = univ ×ˢ {0} from rfl,Measure.prod_prod,hσ,mul_zero]
  have he : ∀ᵐ ω ∂processLaw (centers σ), counting ω A = 0 :=
    (lintegral_eq_zero_iff (measurable_count ha)).mp ((mean_count _ ha).trans h0)
  have hl := fun x => (endpoint_null σ hd x).1
  have hr := fun x => (endpoint_null σ hd x).2
  filter_upwards [he,no_cross σ measL measL hl,no_cross σ measL measR hr,
    no_cross σ measR measL hl,no_cross σ measR measR hr] with ω h hll hlr hrl hrr
  refine ⟨?_,fun s t ht => ⟨hll s t ht,hlr s t ht,hrl s t ht,hrr s t ht⟩⟩
  intro s hs
  have hmem : point ω s ∈ A := ⟨mem_univ _,(add_left_cancel (show (point ω s).1 + (point ω s).2 =
    (point ω s).1 + (0:Space d) by rw [add_zero]; exact hs.symm))⟩
  rw [counting_apply _ ha,sweep_eq_tsum] at h
  have hz := ENNReal.tsum_eq_zero.mp h s
  rw [indicator_of_mem hmem] at hz
  exact one_ne_zero hz

/-- The full ordered factorial moment, in terms of the displacement measure. -/
theorem cloud_second (hd : 0 < d) (hσ : σ {0} = 0) (hw : Measurable (Function.uncurry w)) :
    AEMeasurable (fun ω => factorialTwo (cloud ω) w) (processLaw (centers σ)) ∧
    (∫⁻ ω, factorialTwo (cloud ω) w ∂processLaw (centers σ)) =
      (∫⁻ a, doublet w a ∂centers σ) + (∫⁻ x, ∫⁻ y, w x y) * (σ univ + σ univ)^2 := by
  have h1 := slot_measurable (measDoublet hw)
  have h2 := pair_measurable (measAcross hw)
  have he := (ae_separate σ hd hσ).mono fun _ h => cloud_factorial h w
  refine ⟨(h1.add h2).aemeasurable.congr (Filter.EventuallyEq.symm he),?_⟩
  rw [lintegral_congr_ae he,lintegral_add_left h1,slot_first_moment _ (measDoublet hw),
    slot_second_moment _ (measAcross hw),across_mass σ hw]

omit [IsFiniteMeasure σ] in
theorem cloud_simple {ω : Table (Mark d)} (h : Separate ω) :
    ∃ S : Set (Space d), S.Countable ∧ cloud ω = Measure.count.restrict S := by
  let l := fun s : Slot ω => L (point ω s)
  let r := fun s : Slot ω => R (point ω s)
  let S := range l ∪ range r
  have hc : S.Countable := (countable_range l).union (countable_range r)
  have hz : cloud ω Sᶜ = 0 := by
    rw [cloud_apply _ hc.measurableSet.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    have hl : L (point ω s) ∈ S := Or.inl (mem_range_self s)
    have hr : R (point ω s) ∈ S := Or.inr (mem_range_self s)
    simp [both,hl,hr]
  refine ⟨_,countable_measure_atoms (cloud ω) hc hz ?_⟩
  intro x
  by_cases hx : ∃ s : Slot ω, L (point ω s) = x ∨ R (point ω s) = x
  · obtain ⟨s,hs⟩ := hx
    right
    rw [cloud_apply _ (measurableSet_singleton x),tsum_eq_single s]
    · rcases hs with hL|hR
      · subst x
        simp [both,(h.1 s).symm]
      · subst x
        simp [both,h.1 s]
    · intro t hne
      obtain ⟨h1,h2,h3,h4⟩ := h.2 t s hne
      rcases hs with hL|hR
      · subst x
        simp [both,h1,h3]
      · subst x
        simp [both,h2,h4]
  · left
    push_neg at hx
    rw [cloud_apply _ (measurableSet_singleton x)]
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    simp [both,(hx s).1,(hx s).2]

theorem cloud_stationary (hd : 0 < d) (hσ : σ {0} = 0) (v : Space d) :
    (processLaw (centers σ)).map (fun ω => (cloud ω).map (fun x => v+x)) =
    (processLaw (centers σ)).map cloud := by
  let e : Mark d ≃ₜ Mark d := (IsometryEquiv.addLeft v).toHomeomorph.prodCongr (Homeomorph.refl _)
  have he : MeasurePreserving e (centers σ) (centers σ) :=
    (measurePreserving_add_left volume v).prod (MeasurePreserving.id σ)
  have hs : ∀ᵐ ω ∂processLaw (centers σ), Function.Injective (point ω) := by
    filter_upwards [ae_separate σ hd hσ] with ω hw s t hst
    exact Classical.byContradiction fun hne => (hw.2 s t hne).1 (congrArg L hst)
  have hm : Measurable (fun x : Space d => v+x) := measurable_const.add measurable_id
  have hmap : Measurable (fun ω : Table (Mark d) => (cloud ω).map (fun x => v+x)) :=
    (Measure.measurable_map _ hm).comp measCloud
  ext A hA
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hA
  have hl : Measurable (fun ω : Table (Mark d) => f ((cloud ω).map (fun x => v+x))) := hf.comp hmap
  have hr : Measurable (fun ω : Table (Mark d) => f (cloud ω)) := hf.comp measCloud
  have hi : (∫⁻ ω, f ((cloud ω).map (fun x => v+x)) ∂processLaw (centers σ)) =
      ∫⁻ ω, f (cloud ω) ∂processLaw (centers σ) := by
    refine Paper3.PoissonCode.invariant he hs hl hr ?_
    intro ω η a ha
    apply congrArg f
    ext D hD
    rw [Measure.map_apply hm hD,cloud_apply _ (hm hD),cloud_apply _ hD,← a.tsum_eq]
    apply tsum_congr
    intro s
    rw [← ha s]
    change (D.indicator (fun _ => (1:ℝ≥0∞)) (v+(point ω s).1)) +
      D.indicator (fun _ => (1:ℝ≥0∞)) (v+((point ω s).1+(point ω s).2)) =
      D.indicator (fun _ => (1:ℝ≥0∞)) (v+(point ω s).1) +
      D.indicator (fun _ => (1:ℝ≥0∞)) ((v+(point ω s).1)+(point ω s).2)
    rw [add_assoc v]
  rw [← lintegral_map hf hmap,← lintegral_map hf measCloud] at hi
  simpa only [f,lintegral_indicator hA,setLIntegral_one] using hi

variable {F : Space d → ℝ}

def disp (F : Space d → ℝ) := (volume : Measure (Space d)).withDensity
  (fun x => ENNReal.ofReal (F x / 2))

theorem disp_mass (hi : Integrable F) (hn : ∀ x, 0 ≤ F x) :
    disp F univ = ENNReal.ofReal ((∫ x, F x)/2) := by
  unfold disp
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const 2)
      (ae_of_all _ (fun x => div_nonneg (hn x) (by norm_num))),integral_div]

theorem disp_zero (hd : 0 < d) (F : Space d → ℝ) : disp F {0} = 0 := by
  letI : NeZero d := ⟨hd.ne'⟩
  exact withDensity_absolutelyContinuous _ _ (measure_singleton (0 : Space d))

/-- Change variables from displacement to the position of the second point. -/
theorem forward [IsFiniteMeasure (disp F)] (hm : Measurable F)
    (hw : Measurable (Function.uncurry w)) :
    (∫⁻ a, w (L a) (R a) ∂centers (disp F)) =
    ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (F (y-x)/2) := by
  have ht : Measurable (fun a : Mark d => w (L a) (R a)) := hw.comp (measL.prodMk measR)
  rw [lintegral_prod _ ht.aemeasurable]
  apply lintegral_congr
  intro x
  have hy : Measurable (w x) := hw.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun z => w x (x+z)) := hy.comp (measurable_const.add measurable_id)
  have hk : Measurable (fun y => w x y * ENNReal.ofReal (F (y-x)/2)) :=
    hy.mul ((hm.comp (measurable_id.sub measurable_const)).div_const 2).ennreal_ofReal
  change (∫⁻ z, w x (x+z) ∂disp F) = _
  unfold disp
  rw [lintegral_withDensity_eq_lintegral_mul volume (hm.div_const 2).ennreal_ofReal hg,
    ← (measurePreserving_add_left volume x).lintegral_comp hk]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (F y/2) * w x (x+y) = w x (x+y) * ENNReal.ofReal (F (x+y-x)/2)
  rw [add_sub_cancel_left,mul_comm]

theorem doublet_mass [IsFiniteMeasure (disp F)] (hm : Measurable F)
    (hn : ∀ x, 0 ≤ F x) (he : ∀ x, F (-x) = F x)
    (hw : Measurable (Function.uncurry w)) :
    (∫⁻ a, doublet w a ∂centers (disp F)) =
      ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (F (x-y)) := by
  have ht : Measurable (fun a : Mark d => w (L a) (R a)) := hw.comp (measL.prodMk measR)
  have hs : Measurable (Function.uncurry (fun x y => w y x)) := hw.comp measurable_swap
  have hm' : Measurable (Function.uncurry (fun x y => w y x * ENNReal.ofReal (F (y-x)/2))) :=
    hs.mul ((hm.comp (measurable_snd.sub measurable_fst)).div_const 2).ennreal_ofReal
  have hq : Measurable (Function.uncurry (fun x y => w x y * ENNReal.ofReal (F (y-x)/2))) :=
    hw.mul ((hm.comp (measurable_snd.sub measurable_fst)).div_const 2).ennreal_ofReal
  have hu : Measurable (fun x => ∫⁻ y, w x y * ENNReal.ofReal (F (y-x)/2)) := hq.lintegral_prod_right'
  unfold doublet
  rw [lintegral_add_left ht,forward hm hw,forward (w:=fun x y => w y x) hm hs,
    lintegral_lintegral_swap (f:=fun x y => w y x * ENNReal.ofReal (F (y-x)/2)) hm'.aemeasurable,
    ← lintegral_add_left hu]
  apply lintegral_congr
  intro x
  have hk : Measurable (fun y => w x y * ENNReal.ofReal (F (y-x)/2)) :=
    hq.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hk]
  apply lintegral_congr
  intro y
  have hh : 0 ≤ F (x-y)/2 := div_nonneg (hn _) (by norm_num)
  have heq : F (y-x) = F (x-y) := by rw [← neg_sub x y,he]
  rw [heq,← mul_add,← ENNReal.ofReal_add hh hh,add_halves]

theorem density_sum {M : ℝ} (hM : 0 < M) (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hw : Measurable (Function.uncurry w)) :
    (∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (F (x-y))) +
      (∫⁻ x, ∫⁻ y, w x y) * ENNReal.ofReal M ^ 2 =
    ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (M^2 * (1 + F (x-y) / M^2)) := by
  have hq : Measurable (Function.uncurry (fun x y => w x y * ENNReal.ofReal (F (x-y)))) :=
    hw.mul (hm.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hu : Measurable (fun x => ∫⁻ y, w x y * ENNReal.ofReal (F (x-y))) := hq.lintegral_prod_right'
  have hf : Measurable (fun x => ∫⁻ y, w x y) := hw.lintegral_prod_right'
  rw [← lintegral_mul_const _ hf,← lintegral_add_left hu]
  apply lintegral_congr
  intro x
  have h1 : Measurable (fun y => w x y * ENNReal.ofReal (F (x-y))) :=
    hq.comp (measurable_const.prodMk measurable_id)
  have h2 : Measurable (w x) := hw.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_mul_const _ h2,← lintegral_add_left h1]
  apply lintegral_congr
  intro y
  have heq : M^2 * (1 + F (x-y) / M^2) = F (x-y) + M^2 := by field_simp; ring
  rw [heq,ENNReal.ofReal_add (hn _) (sq_nonneg _),ENNReal.ofReal_pow hM.le,mul_add]

#print axioms Mark
#print axioms centers
#print axioms L
#print axioms R
#print axioms measL
#print axioms measR
#print axioms both
#print axioms doublet
#print axioms across
#print axioms cloud
#print axioms cloud_integral
#print axioms cloud_apply
#print axioms measBoth
#print axioms measCloud
#print axioms measDoublet
#print axioms measAcross
#print axioms Separate
#print axioms cloud_factorial
#print axioms both_mass
#print axioms cloud_mean
#print axioms cloud_local
#print axioms across_mass
#print axioms endpoint_null
#print axioms no_cross
#print axioms ae_separate
#print axioms cloud_second
#print axioms cloud_simple
#print axioms cloud_stationary
#print axioms disp
#print axioms disp_mass
#print axioms disp_zero
#print axioms forward
#print axioms doublet_mass
#print axioms density_sum
end Paper2.PairProcess.Cluster

namespace Paper2.PairProcess
open Cluster
variable {d : ℕ} {F : Space d → ℝ}

/-- The positive pair cluster component of Paper 2 before adding the independent background. -/
theorem positive_pair (hd : 0 < d) (hm : Measurable F) (hi : Integrable F)
    (hn : ∀ x, 0 ≤ F x) (he : ∀ x, F (-x) = F x) (hM : 0 < ∫ x, F x) :
    Realizable d (∫ x, F x) (fun x => 1 + F x / (∫ x, F x)^2) := by
  haveI : IsFiniteMeasure (disp F) := ⟨by rw [disp_mass hi hn]; exact ENNReal.ofReal_lt_top⟩
  have hz := disp_zero hd F
  have hh : 0 ≤ (∫ x, F x)/2 := by positivity
  have hsum : disp F univ + disp F univ = ENNReal.ofReal (∫ x, F x) := by
    rw [disp_mass hi hn,← ENNReal.ofReal_add hh hh,add_halves]
  refine ⟨Table (Mark d),inferInstance,processLaw (centers (disp F)),inferInstance,cloud,
    hM.le,fun x => add_nonneg zero_le_one (div_nonneg (hn x) (sq_nonneg _)),
    measurable_const.add (hm.div_const _),measCloud,cloud_local _,?_,cloud_stationary _ hd hz,?_,?_⟩
  · filter_upwards [ae_separate _ hd hz] with ω h
    exact cloud_simple h
  · intro A hA
    rw [cloud_mean _ hA,hsum]
  · intro w hw
    obtain ⟨ha,hb⟩ := cloud_second _ hd hz hw
    refine ⟨ha,?_⟩
    rw [hb,hsum,doublet_mass hm hn he hw,density_sum hM hm hn hw]

#print axioms positive_pair
end Paper2.PairProcess
end
