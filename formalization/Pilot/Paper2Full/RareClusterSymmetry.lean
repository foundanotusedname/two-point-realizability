import Pilot.Paper2Full.RareClusterTarget

/-! Euclidean invariance of a Cox process with a radial displacement law.
The absence of a hard core is tested by actual ordered pairs in arbitrarily
small open balls. -/
open MeasureTheory Set Paper3.PoissonPartition Paper3.PoissonMarked
open Paper3.PoissonSimple Paper3.PoissonSweep Paper3.PoissonSample
open Paper3.PoissonTransport Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 220000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {k : Space d → ℝ} {ρ b T α : ℝ} {g : Space d → ℝ}
variable {Z : Ω → Measure (Space d)}

theorem isometry_local (μ : Measure (Space d)) [IsLocallyFiniteMeasure μ]
    (e : Space d ≃ᵢ Space d) : IsLocallyFiniteMeasure (μ.map e) := by
  refine ⟨fun x => ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩⟩
  rw [Measure.map_apply e.continuous.measurable Metric.isOpen_ball.measurableSet]
  have he : e ⁻¹' Metric.ball x 1 = Metric.ball (e.symm x) 1 := by
    ext u
    simp only [mem_preimage,Metric.mem_ball]
    rw [← e.dist_eq u (e.symm x),e.apply_symm_apply]
  rw [he]
  exact measure_ball_lt_top

theorem field_isometry (hk : Measurable k) (hrad : ∀ x y, ‖x‖ = ‖y‖ → k x = k y)
    {R : Measure (Space d) → Space d → ℝ}
    (he : ∀ μ, IsLocallyFiniteMeasure μ → ∀ x,
      R μ x = ρ-b*T+T*(∫⁻ u, ENNReal.ofReal (k (x-u)) ∂μ).toReal)
    (e : Space d ≃ᵢ Space d) (μ : Measure (Space d)) (hl : IsLocallyFiniteMeasure μ) (x : Space d) :
    R (μ.map e) (e x) = R μ x := by
  have hm : Measurable (fun u => ENNReal.ofReal (k (e x-u))) :=
    (hk.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [he _ (isometry_local μ e),he _ hl,lintegral_map hm e.continuous.measurable]
  simp_rw [radial_sub e hrad]

theorem isotropic (hd : 0 < d) (hp : IsPair P Z b (fun _ => 1))
    {R : Measure (Space d) → Space d → ℝ} (hR : Measurable (Function.uncurry R))
    (e : Space d ≃ᵢ Space d)
    (hinv : P.map (fun z => (Z z).map e) = P.map Z)
    (he : ∀ μ : Measure (Space d), IsLocallyFiniteMeasure μ → ∀ x : Space d,
      R (μ.map e) (e x) = R μ x) :
    (P.prod (law d)).map (fun p => (draw (R (Z p.1)) p.2).map e) =
      (P.prod (law d)).map (fun p => draw (R (Z p.1)) p.2) := by
  let shift := fun μ : Measure (Space d) => μ.map e
  have hs : Measurable shift := Measure.measurable_map _ e.continuous.measurable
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
    exact congrArg (fun Q => ∫⁻ μ, F μ ∂Q) hinv
  have hi : (∫⁻ p, f (shift (draw (R (Z p.1)) p.2)) ∂P.prod (law d)) =
      ∫⁻ p, f (draw (R (Z p.1)) p.2) ∂P.prod (law d) := by
    have h1 : Measurable (fun p : Ω × Noise d => f (shift (draw (R (Z p.1)) p.2))) := hf.comp md'
    have h2 : Measurable (fun p : Ω × Noise d => f (draw (R (Z p.1)) p.2)) := hf.comp md
    rw [lintegral_prod _ h1.aemeasurable,lintegral_prod _ h2.aemeasurable]
    refine Eq.trans ?_ ht
    apply lintegral_congr_ae
    filter_upwards [hp.locallyFinite] with z hz
    have mr (μ : Measure (Space d)) : Measurable (R μ) := hR.comp measurable_prodMk_left
    exact draw_transport hd (mr (Z z)) (mr (shift (Z z))) e (he (Z z) hz) hf
  rw [← lintegral_map hf md',← lintegral_map hf md] at hi
  simpa only [f,lintegral_indicator hA,setLIntegral_one] using hi

def ballTest (x : Space d) (r : ℝ) (y z : Space d) : ℝ≥0∞ :=
  (Metric.ball x r).indicator (fun _ => (1:ℝ≥0∞)) y *
    (Metric.ball x r).indicator (fun _ => (1:ℝ≥0∞)) z

theorem close_pairs (hp : IsPair P Z ρ g) (hr : 0 < ρ) (hg : ∀ x, 1 ≤ g x)
    (x : Space d) {r : ℝ} (hr' : 0 < r) :
    0 < ∫⁻ z, factorialTwo (Z z) (ballTest x r) ∂P := by
  let B := Metric.ball x r
  let f := B.indicator (fun _ => (1:ℝ≥0∞))
  have hb : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hf : Measurable f := measurable_const.indicator hb
  have hv : 0 < volume B := Metric.measure_ball_pos volume x hr'
  have ht : Measurable (Function.uncurry (ballTest x r)) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [(hp.second _ ht).2]
  calc
    0 < (volume B * volume B) * ENNReal.ofReal (ρ^2) :=
      ENNReal.mul_pos (ENNReal.mul_pos hv.ne' hv.ne').ne' (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
    _ = ∫⁻ y, ∫⁻ z, f y * f z * ENNReal.ofReal (ρ^2) := by
      have hmass : (∫⁻ y, f y) = volume B := by simp only [f,lintegral_indicator hb,setLIntegral_one]
      simp_rw [lintegral_mul_const _ (measurable_const.mul hf),lintegral_const_mul _ hf,hmass]
      rw [lintegral_mul_const _ (hf.mul measurable_const),lintegral_mul_const _ hf,hmass]
    _ ≤ _ := by
      refine lintegral_mono fun y => lintegral_mono fun z => ?_
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_right (sq_nonneg ρ) (hg (y-z)))) (zero_le (f y * f z))

theorem zero_test {μ : Measure Ω} {f : Ω → ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x = 0) :
    (∫⁻ x, f x ∂μ) = 0 := by
  calc
    _ = ∫⁻ _x, (0:ℝ≥0∞) ∂μ := lintegral_congr_ae h
    _ = _ := by simp

theorem no_hard_core (hp : IsPair P Z ρ g) (hr : 0 < ρ) (hg : ∀ x, 1 ≤ g x)
    (x : Space d) {r : ℝ} (hr' : 0 < r) :
    ¬ ∀ᵐ z ∂P, ∀ y w : Space d, 0 < Z z {y} → 0 < Z z {w} → y ≠ w → r ≤ dist y w := by
  intro hcore
  have h := close_pairs hp hr hg x (half_pos hr')
  have hz : ∀ᵐ z ∂P, factorialTwo (Z z) (ballTest x (r/2)) = 0 := by
    filter_upwards [hcore,hp.simple] with z hsep hsimple
    obtain ⟨S,hS,he⟩ := hsimple
    have hatom : ∀ᵐ y ∂Z z, 0 < Z z {y} := by
      rw [he]
      filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
      rw [Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_left.mpr (singleton_subset_iff.mpr hy),Measure.count_singleton]
      exact zero_lt_one
    unfold factorialTwo
    apply zero_test
    filter_upwards [hatom] with y hy
    apply zero_test
    filter_upwards [hatom] with w hw
    by_cases heq : y = w
    · simp [heq]
    by_cases hyb : y ∈ Metric.ball x (r/2)
    · by_cases hwb : w ∈ Metric.ball x (r/2)
      · have ht := dist_triangle y x w
        rw [dist_comm x w] at ht
        linarith [hsep y w hy hw heq,Metric.mem_ball.mp hyb,Metric.mem_ball.mp hwb]
      · simp [ballTest,hwb]
    · simp [ballTest,hyb]
  exact h.ne' (zero_test hz)

theorem radial_realization (hd : 0 < d) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1) (hr : 0 < ρ) (ha : 0 < α)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) :
    ∃ Y : Noise d × Noise d → Measure (Space d),
      IsPair ((law d).prod (law d)) Y ρ (fun x => 1 + α * targetKernel k x) ∧
      (∀ e : Space d ≃ᵢ Space d, ((law d).prod (law d)).map (fun p => (Y p).map e) =
        ((law d).prod (law d)).map Y) ∧
      ∀ r : ℝ, 0 < r → ¬ ∀ᵐ p ∂(law d).prod (law d), ∀ y w : Space d,
        0 < Y p {y} → 0 < Y p {w} → y ≠ w → r ≤ dist y w := by
  have hp := parent_pair hd (show 0 ≤ 1/α by positivity)
  have hb : 1/α*(ρ*α) ≤ ρ := by field_simp
  have hq : 1/α*(ρ*α)^2 = ρ^2*α := by field_simp; ring
  obtain ⟨R,hR,he,h⟩ := prescribed hd hp hs hc hn hm hr ha (mul_pos hr ha).le hb hq
  refine ⟨_,h,?_,?_⟩
  · intro e
    exact isotropic hd hp hR e (fixed_isometry hd _ e) (field_isometry hs.measurable hrad he e)
  · intro r hr'
    exact no_hard_core h hr (fun x => le_add_of_nonneg_right
      (mul_nonneg ha.le (targetKernel_nonneg hn x))) 0 hr'

#print axioms isometry_local
#print axioms field_isometry
#print axioms isotropic
#print axioms ballTest
#print axioms close_pairs
#print axioms zero_test
#print axioms no_hard_core
#print axioms radial_realization
end Paper2.Rare.Cox
end
