import Pilot.Paper2Full.PeriodMeasurableLocal

/-!
# Measurability of localization and transfer of vague law tests

Tests on locally finite measures extend measurably to all measures by
sending the exceptional locus to zero. Thus a convergence theorem stated
on laws of raw measures supplies every bounded continuous configuration test.
-/

open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem measurable_locally_finite_locus (d : ℕ) :
    MeasurableSet {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} := by
  have he : {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} =
      ⋂ n : ℕ, {ξ : Measure (Space d) | ξ (Metric.closedBall 0 (n:ℝ)) < ∞} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro hl n
      haveI := hl
      exact (isCompact_closedBall _ _).measure_lt_top
    · intro h
      constructor
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
      exact ⟨_,mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hn))
        Metric.ball_subset_closedBall,h n⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => measurableSet_lt
    (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet) measurable_const

variable [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem measurable_localize : Measurable (localize (d := d)) := by
  apply measurable_local_config
  intro f hf _ hn
  let F (ξ : Measure (Space d)) := (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal
  have hm : Measurable F := (Measure.measurable_lintegral hf.measurable.ennreal_ofReal).ennreal_toReal
  have he : (fun ξ : Measure (Space d) => localIntegral (localize ξ) f) =
      {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ}.indicator F := by
    funext ξ
    by_cases hl : IsLocallyFiniteMeasure ξ
    · rw [indicator_of_mem (show ξ ∈ {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} from hl),
        localIntegral,localize_val hl]
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.measurable.aestronglyMeasurable
    · simp [indicator,localIntegral,localize,hl]
  rw [he]
  exact hm.indicator (measurable_locally_finite_locus d)

omit [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)] in
theorem localize_config (ξ : LocalConfig d) : localize ξ.val = ξ := by
  exact Subtype.ext (localize_val ξ.property)

theorem transfer_observation_law (P : ∀ n, Measure (Ξ n))
    (X : Ω → LocalConfig d) (Y : ∀ n, Ξ n → LocalConfig d)
    (hx : Measurable (fun z => (X z).val)) (hy : ∀ n, Measurable (fun z => (Y n z).val))
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂(P n).map (fun z => (Y n z).val)) atTop
        (𝓝 (∫ ξ, F ξ ∂μ.map (fun z => (X z).val)))) :
    ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ z, F (Y n z) ∂P n) atTop (𝓝 (∫ z, F (X z) ∂μ)) := by
  rintro F hf ⟨B,hB⟩
  let G (ξ : Measure (Space d)) := F (localize ξ)
  have hg : Measurable G := hf.measurable.comp measurable_localize
  have hc : Continuous (fun ξ : LocalConfig d => G ξ.val) := by
    simp only [G,localize_config]
    exact hf
  have he {A : Type} [MeasurableSpace A] (m : Measure A) (Z : A → LocalConfig d)
      (h : Measurable (fun z => (Z z).val)) :
      (∫ ξ, G ξ ∂m.map (fun z => (Z z).val)) = ∫ z, F (Z z) ∂m := by
    rw [integral_map h.aemeasurable hg.aestronglyMeasurable]
    simp only [G,localize_config]
  have ht := hw G hg hc ⟨B,fun ξ => hB (localize ξ)⟩
  rw [he μ X hx] at ht
  exact ht.congr' (Eventually.of_forall fun n => he (P n) (Y n) (hy n))

#print axioms measurable_locally_finite_locus
#print axioms measurable_localize
#print axioms localize_config
#print axioms transfer_observation_law
end Paper2.Period
