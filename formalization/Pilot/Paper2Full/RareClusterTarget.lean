import Pilot.Paper2Full.RareClusterPoisson
import Pilot.Paper2Full.ShotField

/-! The shot-noise field of a stationary parent process. A measurable
representative agrees at every location on every locally finite input. -/
open MeasureTheory Set Paper3.PoissonMarked Paper3.PoissonSimple Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 12000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure (Space d)} {ρ α b T : ℝ} {k : Space d → ℝ}

theorem field_version (hk : Measurable k) (ρ b T : ℝ) :
    ∃ R : Measure (Space d) → Space d → ℝ, Measurable (Function.uncurry R) ∧
      ∀ μ, IsLocallyFiniteMeasure μ → ∀ x,
      R μ x = ρ-b*T+T*(∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ).toReal := by
  let f := fun (p : Measure (Space d) × Space d) (u : Space d) => ENNReal.ofReal (k (p.2-u))
  have hf : Measurable (Function.uncurry f) :=
    (hk.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).ennreal_ofReal
  obtain ⟨q,hq,he⟩ := measurable_version (Z:=Prod.fst) measurable_fst hf
  refine ⟨fun μ x => ρ-b*T+T*(q (μ,x)).toReal,
    measurable_const.add (measurable_const.mul hq.ennreal_toReal),?_⟩
  intro μ hμ x
  change ρ-b*T+T*(q (μ,x)).toReal = _
  rw [he (μ,x) hμ]

theorem shift_local (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ] (v : Space d) :
    IsLocallyFiniteMeasure (μ.map (fun u => v+u)) := by
  refine ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩⟩
  have hmap : Measurable (fun u : Space d => v+u) := measurable_const.add measurable_id
  rw [Measure.map_apply hmap Metric.isOpen_ball.measurableSet]
  have he : (fun u : Space d => v+u) ⁻¹' Metric.ball x 1 = Metric.ball (x-v) 1 := by
    ext u
    simp only [mem_preimage,Metric.mem_ball,dist_eq_norm]
    rw [show v+u-x = u-(x-v) by abel]
  rw [he]
  exact measure_ball_lt_top

theorem field_transport (hk : Measurable k) {R : Measure (Space d) → Space d → ℝ}
    (he : ∀ μ, IsLocallyFiniteMeasure μ → ∀ x,
      R μ x = ρ-b*T+T*(∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ).toReal)
    (μ : Measure (Space d)) (hl : IsLocallyFiniteMeasure μ) (v x : Space d) :
    R (μ.map (fun u => v+u)) (v+x) = R μ x := by
  have hm : Measurable (fun u => ENNReal.ofReal (k (v+x-u))) :=
    (hk.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hmap : Measurable (fun u : Space d => v+u) := measurable_const.add measurable_id
  rw [he _ (shift_local μ v),he _ hl,lintegral_map hm hmap]
  simp only [add_sub_add_left_eq_sub]

variable [IsProbabilityMeasure P]

theorem intensity_mean (hp : IsPair P Z b (fun _ => 1)) (hs : Continuous k)
    (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    (ρ T : ℝ) (x : Space d) :
    Integrable (fun z => ρ-b*T+T*field Z k x z) P ∧
    (∫ z, ρ-b*T+T*field Z k x z ∂P) = ρ := by
  obtain ⟨hi,hx⟩ := field_mean hp hs hc hn hm x
  refine ⟨(integrable_const _).add (hi.const_mul T),?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul T),integral_const,integral_const_mul,hx]
  simp
  ring

omit [IsProbabilityMeasure P] in
theorem convert_mean {F G : Ω → ℝ} {c : ℝ} (hi : Integrable G P) (hn : ∀ z, 0 ≤ G z)
    (hv : ∀ᵐ z ∂P, F z = G z) (he : (∫ z, G z ∂P) = c) :
    (∫⁻ z, ENNReal.ofReal (F z) ∂P) = ENNReal.ofReal c := by
  refine (lintegral_congr_ae (hv.mono (fun _ h => congrArg ENNReal.ofReal h))).trans ?_
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)).symm.trans (congrArg ENNReal.ofReal he)

omit [IsProbabilityMeasure P] in
theorem convert_pair {F G U V : Ω → ℝ} {c : ℝ} (hi : Integrable (fun z => U z * V z) P)
    (hu : ∀ z, 0 ≤ U z) (hv : ∀ z, 0 ≤ V z) (h1 : ∀ᵐ z ∂P, F z = U z)
    (h2 : ∀ᵐ z ∂P, G z = V z) (he : (∫ z, U z * V z ∂P) = c) :
    (∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (G z) ∂P) = ENNReal.ofReal c := by
  calc
    _ = ∫⁻ z, ENNReal.ofReal (U z * V z) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [h1,h2] with z hz hz'
      rw [hz,hz',ENNReal.ofReal_mul (hu z)]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
      mul_nonneg (hu z) (hv z))).symm.trans (congrArg ENNReal.ofReal he)

omit [IsProbabilityMeasure P] in
theorem random_simple (hd : 0 < d) (P : Measure Ω) (L : Ω → Space d → ℝ) :
    ∀ᵐ p ∂P.prod (law d), ∃ S : Set (Space d), S.Countable ∧
      draw (L p.1) p.2 = Measure.count.restrict S := by
  have hq : Measure.QuasiMeasurePreserving Prod.snd (P.prod (law d)) (law d) :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [hq.ae (ae_simple d hd)] with p h
  exact draw_simple (L p.1) h.1

theorem assemble (hd : 0 < d) {L : Ω → Space d → ℝ} {g : Space d → ℝ}
    (hr : 0 ≤ ρ) (hn : ∀ x, 0 ≤ g x) (hm : Measurable g)
    (hL : Measurable (Function.uncurry L))
    (hstat : ∀ v : Space d, (P.prod (law d)).map (fun p => (draw (L p.1) p.2).map (fun x => v+x)) =
      (P.prod (law d)).map (fun p => draw (L p.1) p.2))
    (h1 : ∀ x, (∫⁻ z, ENNReal.ofReal (L z x) ∂P) = ENNReal.ofReal ρ)
    (h2 : ∀ x y, (∫⁻ z, ENNReal.ofReal (L z x) * ENNReal.ofReal (L z y) ∂P) =
      ENNReal.ofReal (ρ^2 * g (x-y))) :
    IsPair (P.prod (law d)) (fun p => draw (L p.1) p.2) ρ g :=
  IsPair.mk (Ω:=Ω × Noise d) (P:=P.prod (law d)) (Z:=fun p => draw (L p.1) p.2)
    (ρ:=ρ) (g:=g) hr hn hm (meas_draw (L:=L) hL)
    (random_local (P:=P) (L:=L) (ρ:=ρ) hL h1) (random_simple hd P L) hstat
    (fun A ha => random_first (P:=P) (L:=L) (ρ:=ρ) (A:=A) hL h1 ha)
    (fun w hw => random_second (P:=P) (ρ:=ρ) (g:=g) (L:=L) (w:=w) hd hL h2 hw)

theorem prescribed (hd : 0 < d) (hp : IsPair P Z b (fun _ => 1))
    (hs : Continuous k) (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    (hr : 0 < ρ) (ha : 0 < α) (ht : 0 ≤ T) (hb : b*T ≤ ρ) (heq : b*T^2 = ρ^2*α) :
    ∃ R : Measure (Space d) → Space d → ℝ, Measurable (Function.uncurry R) ∧
      (∀ μ, IsLocallyFiniteMeasure μ → ∀ x,
        R μ x = ρ-b*T+T*(∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ).toReal) ∧
      IsPair (P.prod (law d)) (fun p => draw (R (Z p.1)) p.2) ρ
        (fun x => 1 + α * targetKernel k x) := by
  obtain ⟨R,hR,he⟩ := field_version hs.measurable ρ b T
  refine ⟨R,hR,he,?_⟩
  have hshift := field_transport (k:=k) (ρ:=ρ) (b:=b) (T:=T) hs.measurable he
  have hL : Measurable (Function.uncurry (fun z => R (Z z))) :=
    hR.comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd)
  refine assemble (P:=P) (L:=fun z => R (Z z)) (g:=fun x => 1 + α * targetKernel k x)
    hd hr.le ?_ ?_ hL (stationary hd hp hR hshift) ?_ ?_
  · exact fun x => add_nonneg zero_le_one (mul_nonneg ha.le (targetKernel_nonneg hn x))
  · exact measurable_const.add (measurable_const.mul (targetKernel_continuous hs hc).measurable)
  · intro x
    obtain ⟨hi,hx⟩ := intensity_mean hp hs hc hn hm ρ T x
    refine convert_mean hi ?_ ?_ hx
    · exact fun _ => add_nonneg (sub_nonneg.mpr hb) (mul_nonneg ht ENNReal.toReal_nonneg)
    · exact hp.locallyFinite.mono fun z hz => he (Z z) hz x
  · intro x y
    obtain ⟨hi,hxy⟩ := intensity_pair hp hs hc hn hm x y ρ T
    refine convert_pair (U:=fun z => ρ-b*T+T*field Z k x z)
      (V:=fun z => ρ-b*T+T*field Z k y z) hi ?_ ?_ ?_ ?_ ?_
    · exact fun _ => add_nonneg (sub_nonneg.mpr hb) (mul_nonneg ht ENNReal.toReal_nonneg)
    · exact fun _ => add_nonneg (sub_nonneg.mpr hb) (mul_nonneg ht ENNReal.toReal_nonneg)
    · exact hp.locallyFinite.mono fun z hz => he (Z z) hz x
    · exact hp.locallyFinite.mono fun z hz => he (Z z) hz y
    · refine hxy.trans ?_
      rw [heq]
      ring

/-- Every positive amplitude and intensity, without a smallness hypothesis. -/
theorem realizable (hd : 0 < d) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1) (hr : 0 < ρ) (ha : 0 < α) :
    Realizable d ρ (fun x => 1 + α * targetKernel k x) := by
  have hp := parent_pair hd (show 0 ≤ 1/α by positivity)
  have hb : 1/α*(ρ*α) ≤ ρ := by field_simp
  have hq : 1/α*(ρ*α)^2 = ρ^2*α := by field_simp; ring
  obtain ⟨R,_,_,h⟩ := prescribed hd hp hs hc hn hm hr ha (mul_pos hr ha).le hb hq
  exact ⟨Noise d × Noise d,inferInstance,(law d).prod (law d),inferInstance,_,h⟩

/-- The same density is maintained at each rare-cluster parameter T. -/
theorem rare_family (hd : 0 < d) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1) (hr : 0 < ρ) (ha : 0 < α)
    (ht : 2*α*ρ < T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ Z : Ω → Measure (Space d), IsPair P Z (α*ρ^2/T^2) (fun _ => 1) ∧
    ∃ R : Measure (Space d) → Space d → ℝ, Measurable (Function.uncurry R) ∧
      (∀ μ, IsLocallyFiniteMeasure μ → ∀ x,
        R μ x = ρ-(α*ρ^2/T^2)*T+T*(∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ).toReal) ∧
      IsPair (P.prod (law d)) (fun p => draw (R (Z p.1)) p.2) ρ
        (fun x => 1 + α * targetKernel k x) := by
  have ht' : 0 < T := lt_trans (by positivity) ht
  have hp := parent_pair hd (show 0 ≤ α*ρ^2/T^2 by positivity)
  have hb : α*ρ^2/T^2*T ≤ ρ := by
    rw [show α*ρ^2/T^2*T = ρ*(α*ρ)/T by field_simp; ring]
    exact (div_le_iff₀ ht').mpr (mul_le_mul_of_nonneg_left (by nlinarith [mul_pos ha hr]) hr.le)
  have hq : α*ρ^2/T^2*T^2 = ρ^2*α := by field_simp; ring
  exact ⟨Noise d,inferInstance,law d,inferInstance,_,hp,prescribed hd hp hs hc hn hm hr ha ht'.le hb hq⟩

#print axioms field_version
#print axioms shift_local
#print axioms field_transport
#print axioms intensity_mean
#print axioms convert_mean
#print axioms convert_pair
#print axioms random_simple
#print axioms assemble
#print axioms prescribed
#print axioms realizable
#print axioms rare_family
end Paper2.Rare.Cox
end
