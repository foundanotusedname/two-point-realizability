import Pilot.Paper2Full.RareCluster

/-! Averaging the projected Poisson process over a measurable intensity field. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked
open Paper3.PoissonSimple Paper3.PoissonSweep Paper3.PoissonSample
open Paper3.PoissonTransport Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 12000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : Ω → Space d → ℝ} {ρ b : ℝ} {g : Space d → ℝ}
variable {Z : Ω → Measure (Space d)}

theorem draw_transport (hd : 0 < d) {l r : Space d → ℝ} (hl : Measurable l) (hr : Measurable r)
    (e : Space d ≃ᵢ Space d) (he : ∀ x, r (e x) = l x)
    {f : Measure (Space d) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ η, f ((draw l η).map e) ∂law d) = ∫⁻ η, f (draw r η) ∂law d := by
  haveI : IsLocallyFiniteMeasure (intensity d) := by unfold intensity; infer_instance
  have md (k : Space d → ℝ) (hk : Measurable k) : Measurable (draw k) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [draw_apply _ _ hA]
    exact Paper3.PoissonSlotSum.slot_measurable (meas_under hk (measurable_const.indicator hA))
  have hs := (ae_simple d hd).mono fun _ h => h.2.2
  have hm := e.continuous.measurable
  have h1 : Measurable (fun η => f ((draw l η).map e)) :=
    hf.comp ((Measure.measurable_map _ hm).comp (md l hl))
  have h2 : Measurable (fun η => f (draw r η)) := hf.comp (md r hr)
  refine Paper3.PoissonCode.invariant (intensity_preserving e) hs h1 h2 ?_
  intro ξ η a ha
  apply congrArg f
  ext D hD
  rw [Measure.map_apply hm hD,draw_apply _ _ (hm hD),draw_apply _ _ hD,← a.tsum_eq]
  apply tsum_congr
  intro s
  rw [← ha s,spaceTimeMap_apply]
  simp only [under,he,Set.indicator,Set.mem_preimage]

theorem stationary (hd : 0 < d) (hp : IsPair P Z b (fun _ => 1))
    {R : Measure (Space d) → Space d → ℝ} (hR : Measurable (Function.uncurry R))
    (he : ∀ μ : Measure (Space d), IsLocallyFiniteMeasure μ → ∀ v x : Space d,
      R (μ.map (fun u => v+u)) (v+x) = R μ x) (v : Space d) :
    (P.prod (law d)).map (fun p => (draw (R (Z p.1)) p.2).map (fun x => v+x)) =
      (P.prod (law d)).map (fun p => draw (R (Z p.1)) p.2) := by
  let e := IsometryEquiv.addLeft v
  let shift := fun μ : Measure (Space d) => μ.map (fun x => v+x)
  have hs : Measurable shift := Measure.measurable_map _ (measurable_const.add measurable_id)
  have hL : Measurable (Function.uncurry (fun z => R (Z z))) :=
    hR.comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd)
  have md := meas_draw hL
  have md' : Measurable (fun p : Ω × Noise d => shift (draw (R (Z p.1)) p.2)) := hs.comp md
  ext A hA
  let f := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hA
  let F := fun μ : Measure (Space d) => ∫⁻ η, f (draw (R μ) η) ∂law d
  have hF : Measurable F := (hf.comp (meas_draw hR)).lintegral_prod_right'
  have ht : (∫⁻ z, F (shift (Z z)) ∂P) = ∫⁻ z, F (Z z) ∂P := by
    have hsZ : Measurable (fun z => shift (Z z)) := hs.comp hp.measurable
    rw [← lintegral_map hF hsZ,← lintegral_map hF hp.measurable]
    exact congrArg (fun Q => ∫⁻ μ, F μ ∂Q) (hp.stationary v)
  have hi : (∫⁻ p, f (shift (draw (R (Z p.1)) p.2)) ∂P.prod (law d)) =
      ∫⁻ p, f (draw (R (Z p.1)) p.2) ∂P.prod (law d) := by
    have h1 : Measurable (fun p : Ω × Noise d => f (shift (draw (R (Z p.1)) p.2))) := hf.comp md'
    have h2 : Measurable (fun p : Ω × Noise d => f (draw (R (Z p.1)) p.2)) := hf.comp md
    rw [lintegral_prod _ h1.aemeasurable,lintegral_prod _ h2.aemeasurable]
    refine Eq.trans ?_ ht
    apply lintegral_congr_ae
    filter_upwards [hp.locallyFinite] with z hz
    have mr (μ : Measure (Space d)) : Measurable (R μ) := hR.comp measurable_prodMk_left
    exact draw_transport hd (mr (Z z)) (mr (shift (Z z))) e (he (Z z) hz v) hf
  rw [← lintegral_map hf md',← lintegral_map hf md] at hi
  simpa only [f,lintegral_indicator hA,setLIntegral_one] using hi

variable [IsProbabilityMeasure P]

theorem random_first (hL : Measurable (Function.uncurry L))
    (h1 : ∀ x, (∫⁻ z, ENNReal.ofReal (L z x) ∂P) = ENNReal.ofReal ρ)
    {A : Set (Space d)} (ha : MeasurableSet A) :
    (∫⁻ p, draw (L p.1) p.2 A ∂P.prod (law d)) = volume A * ENNReal.ofReal ρ := by
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator ha
  have hm : Measurable (fun p : Ω × Space d => f p.2 * ENNReal.ofReal (L p.1 p.2)) :=
    (hf.comp measurable_snd).mul hL.ennreal_ofReal
  have hx (x : Space d) : Measurable (fun z => ENNReal.ofReal (L z x)) :=
    hL.ennreal_ofReal.comp measurable_prodMk_right
  have hl (z : Ω) : Measurable (L z) := hL.comp measurable_prodMk_left
  have hdraw : Measurable (fun p : Ω × Noise d => draw (L p.1) p.2 A) :=
    (Measure.measurable_coe ha).comp (meas_draw hL)
  rw [lintegral_prod _ hdraw.aemeasurable]
  simp_rw [conditional_first (hl _) ha]
  change (∫⁻ z, ∫⁻ x, f x * ENNReal.ofReal (L z x) ∂volume ∂P) = _
  rw [lintegral_lintegral_swap (f:=fun z x => f x * ENNReal.ofReal (L z x)) hm.aemeasurable]
  simp_rw [lintegral_const_mul _ (hx _),h1]
  rw [lintegral_mul_const _ hf]
  simp only [f,lintegral_indicator ha,setLIntegral_one]

theorem random_local (hL : Measurable (Function.uncurry L))
    (h1 : ∀ x, (∫⁻ z, ENNReal.ofReal (L z x) ∂P) = ENNReal.ofReal ρ) :
    ∀ᵐ p ∂P.prod (law d), IsLocallyFiniteMeasure (draw (L p.1) p.2) := by
  have hall : ∀ᵐ p ∂P.prod (law d), ∀ n : ℕ, draw (L p.1) p.2 (Metric.closedBall 0 (n:ℝ)) < ∞ := by
    apply ae_all_iff.mpr
    intro n
    apply ae_lt_top ((Measure.measurable_coe measurableSet_closedBall).comp (meas_draw hL))
    change (∫⁻ p, draw (L p.1) p.2 (Metric.closedBall 0 (n:ℝ)) ∂P.prod (law d)) ≠ ∞
    rw [random_first hL h1 measurableSet_closedBall]
    exact ENNReal.mul_ne_top (isCompact_closedBall (0:Space d) (n:ℝ)).measure_lt_top.ne
      ENNReal.ofReal_ne_top
  filter_upwards [hall] with p hp
  refine ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩⟩
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Space d)).mp
    (Metric.isBounded_ball (x:=x) (r:=1))
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hp n)

theorem random_second (hd : 0 < d) (hL : Measurable (Function.uncurry L))
    (h2 : ∀ x y, (∫⁻ z, ENNReal.ofReal (L z x) * ENNReal.ofReal (L z y) ∂P) =
      ENNReal.ofReal (ρ^2 * g (x-y))) {w : Space d → Space d → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) :
    AEMeasurable (fun p => factorialTwo (draw (L p.1) p.2) w) (P.prod (law d)) ∧
    (∫⁻ p, factorialTwo (draw (L p.1) p.2) w ∂P.prod (law d)) =
      ∫⁻ x, ∫⁻ y, w x y * ENNReal.ofReal (ρ^2 * g (x-y)) := by
  have hs : Measure.QuasiMeasurePreserving Prod.snd (P.prod (law d)) (law d) :=
    Measure.quasiMeasurePreserving_snd
  have he := (hs.ae (ae_simple d hd)).mono fun p h => draw_factorial (L p.1) h.1 w
  have hm := (meas_pairs hL hw).aemeasurable.congr (Filter.EventuallyEq.symm he)
  refine ⟨hm,?_⟩
  have hl (z : Ω) : Measurable (L z) := hL.comp measurable_prodMk_left
  let F := fun z x y => w x y * (ENNReal.ofReal (L z x) * ENNReal.ofReal (L z y))
  have hF : Measurable (fun p : (Ω × Space d) × Space d => F p.1.1 p.1.2 p.2) :=
    (hw.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      ((hL.ennreal_ofReal.comp measurable_fst).mul
        (hL.ennreal_ofReal.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hf (x : Space d) : Measurable (Function.uncurry (fun z y => F z x y)) :=
    hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_prod _ hm]
  simp_rw [conditional_second hd (hl _) hw]
  have hg : Measurable (Function.uncurry (fun z x => ∫⁻ y, F z x y)) :=
    hF.lintegral_prod_right' (ν:=(volume : Measure (Space d)))
  change (∫⁻ z, ∫⁻ x, ∫⁻ y, F z x y ∂volume ∂volume ∂P) = _
  rw [lintegral_lintegral_swap (f:=fun z x => ∫⁻ y, F z x y) hg.aemeasurable]
  apply lintegral_congr
  intro x
  rw [lintegral_lintegral_swap (f:=fun z y => F z x y) (hf x).aemeasurable]
  apply lintegral_congr
  intro y
  have hx (u : Space d) : Measurable (fun z => ENNReal.ofReal (L z u)) :=
    hL.ennreal_ofReal.comp measurable_prodMk_right
  unfold F
  rw [lintegral_const_mul _ ((hx x).mul (hx y)),h2]

#print axioms draw_transport
#print axioms stationary
#print axioms random_first
#print axioms random_local
#print axioms random_second
end Paper2.Rare.Cox
end
