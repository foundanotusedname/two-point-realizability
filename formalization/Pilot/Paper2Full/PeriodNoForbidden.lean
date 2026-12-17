import Pilot.Paper2Full.PeriodForbiddenRegion
import Pilot.Paper2Full.PeriodDLRFourth
import Pilot.Paper2Full.RadialDecay

/-! The same exponential pair bound holds in all DLR window mixtures. -/
open Set Metric Filter Topology MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ
  Paper2.Selection Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 4100000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem measure_forbidden_region (D : Set ℝ) (k : ℕ) :
    (volume.prod volume) (forbiddenRegion (d:=d) D k) ≠ ∞ := by
  have hsub : forbiddenRegion (d:=d) D k ⊆ (ball 0 (k:ℝ)) ×ˢ (ball 0 (k:ℝ)) := by
    intro p hp
    exact ⟨mem_ball.mpr (by rw [dist_zero_right]; exact hp.1),
      mem_ball.mpr (by rw [dist_zero_right]; exact hp.2.1)⟩
  apply ne_top_of_le_ne_top _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne

theorem forbidden_slot_probability {i j : ℕ} (hij : i ≠ j) {D : Set ℝ} {k : ℕ}
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    {u : Space d → ℝ≥0∞} (hu : Measurable u) (bu : ∀ x, u x ≤ 1)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H)
    (hbad : ∀ x y : Space d, (x,y) ∈ forbiddenRegion D k → v (x-y) = 10*H) :
    (law μ (ENNReal.ofReal (Real.exp H)) u (repulsion v)).map slots
        (pairEvent i j (forbiddenRegion D k)) ≤
      ENNReal.ofReal (Real.exp (-8*H)) * (volume.prod volume) (forbiddenRegion (d:=d) D k) := by
  let A := forbiddenRegion (d:=d) D k
  let f := A.indicator (fun _ => (1:ℝ≥0∞))
  let F (x : Fin 2 → Space d) := f (x 0,x 1)
  have ha : MeasurableSet A := (forbiddenRegion_open _ _).measurableSet
  have hf : Measurable f := measurable_const.indicator ha
  have hF : Measurable F := hf.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hs (x : Fin 2 → Space d) (hx : F x ≠ 0) : v (x 0 - x 1) = 10*H := by
    apply hbad
    exact Classical.byContradiction fun hn => hx (indicator_of_not_mem hn _)
  have htest (x : Box (Space d)) : (pairEvent i j A).indicator (fun _ => (1:ℝ≥0∞)) (slots x) ≤
      ordered 2 x.1 F x.2 := by
    obtain ⟨n,x⟩ := x
    simpa only [shiftedSample,sub_zero,F,f] using pairEvent_indicator hij A 0 ⟨n,x⟩
  have he := (pairEvent_open i j (forbiddenRegion_open (d:=d) D k)).measurableSet
  have hg : Measurable ((pairEvent i j A).indicator (1 : Listings d → ℝ≥0∞)) :=
    measurable_const.indicator he
  rw [← lintegral_indicator_one he,lintegral_map hg (slots_measurable d)]
  refine (lintegral_mono htest).trans ((exterior_forbidden_bound μ hu bu hv hr hh hF hs).trans ?_)
  refine mul_le_mul' le_rfl ?_
  have hb := shifted_product_bound μ hμ 0 hf
  refine (show (∫⁻ y, F y ∂tuples μ 2) ≤ ∫⁻ p, A.indicator (1 : Space d × Space d → ℝ≥0∞) p
    ∂volume.prod volume from ?_).trans (lintegral_indicator_one ha).le
  simpa only [sub_zero,F,f,Pi.one_def] using hb

theorem forbidden_slot_limit (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ℕ → Ω → Measure (Space d)) (hl : ∀ n, ∀ᵐ sample ∂P n, IsLocallyFiniteMeasure (Z n sample))
    (s : ℕ → Set (Space d)) [∀ n, IsFiniteMeasure (volume.restrict (s n))]
    (B : ℕ → Measure (Box (Space d))) (a : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (v : ℕ → Space d → ℝ) (hv : ∀ n, Continuous (v n))
    (hr : ∀ n x y, ‖x‖ = ‖y‖ → v n x = v n y)
    {D : Set ℝ} (hbad : ∀ n x, ‖x‖ ≤ (a n:ℝ) → (a n:ℝ)⁻¹ ≤ infDist ‖x‖ D →
      v n x = 10*(a n:ℝ)^2)
    (hK : ∀ n, ∀ H : Box (Space d) → ℝ≥0∞, Measurable H →
      (∫⁻ x, H x ∂B n) = ∫⁻ sample, ∫⁻ x, H x ∂law (volume.restrict (s n))
        (ENNReal.ofReal (Real.exp ((a n:ℝ)^2)))
        (field (fun x y => ENNReal.ofReal (v n (x-y))) (fun _ _ => 0) ((Z n sample).restrict (s n)ᶜ))
        (repulsion (v n)) ∂P n)
    (i j : ℕ) (hij : i ≠ j) (k : ℕ) :
    Tendsto (fun n => (B n).map slots (pairEvent i j (forbiddenRegion D k))) atTop (𝓝 0) := by
  let A := forbiddenRegion (d:=d) D k
  let M := (volume.prod volume) A
  have hM : M ≠ ∞ := measure_forbidden_region D k
  have ht : Tendsto (fun n => (a n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hb : Tendsto (fun n => ENNReal.ofReal (Real.exp (-8*(a n:ℝ)^2)) * M) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using ENNReal.Tendsto.mul_const (suppress_limit.comp ha) (Or.inr hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(k:ℝ)))] with n hn
  have hforbid (x y : Space d) (h : (x,y) ∈ A) : v n (x-y) = 10*(a n:ℝ)^2 := by
    change ‖x‖ < (k:ℝ) ∧ ‖y‖ < (k:ℝ) ∧ (k:ℝ)⁻¹ < infDist (dist x y) D at h
    rw [dist_eq_norm] at h
    have hk : 0 < (k:ℝ) := lt_of_le_of_lt (norm_nonneg _) h.1
    have hneg : (a n:ℝ)⁻¹ ≤ (k:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hk (show (k:ℝ) ≤ (a n:ℝ) by linarith)
    exact hbad n _ ((norm_sub_le x y).trans (by linarith [h.1,h.2.1])) (hneg.trans h.2.2.le)
  let E := pairEvent i j A
  have he : MeasurableSet E := (pairEvent_open i j (forbiddenRegion_open _ _)).measurableSet
  let H : Box (Space d) → ℝ≥0∞ := fun x => E.indicator 1 (slots x)
  have hf : Measurable (E.indicator (1 : Listings d → ℝ≥0∞)) := measurable_const.indicator he
  have hH : Measurable H := hf.comp (slots_measurable d)
  rw [← lintegral_indicator_one he,lintegral_map hf (slots_measurable d)]
  change (∫⁻ x, H x ∂B n) ≤ _
  rw [hK n H hH]
  refine le_trans (b:= ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (-8*(a n:ℝ)^2)) * M ∂P n) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [hl n] with sample hsample
  haveI : IsLocallyFiniteMeasure (Z n sample) := hsample
  obtain ⟨hu,bu⟩ := external_weight (v n) (hv n) ((Z n sample).restrict (s n)ᶜ)
    (Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self)
  have hbound := forbidden_slot_probability hij (volume.restrict (s n)) Measure.restrict_le_self
    hu bu (hv n) (hr n) (sq_nonneg (a n:ℝ)) hforbid
  rw [← lintegral_indicator_one he,lintegral_map hf (slots_measurable d)] at hbound
  exact hbound

#print axioms measure_forbidden_region
#print axioms forbidden_slot_probability
#print axioms forbidden_slot_limit
end Paper2.Period
