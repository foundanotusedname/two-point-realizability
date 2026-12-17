import Pilot.Paper2Full.PeriodObservationLaw
import Pilot.Paper2Full.PeriodRawLaw
import Pilot.Paper2Full.PeriodJointTest

/-!
# Weak convergence from expanding restrictions

A fixed Laplace test has exactly the same value on the truncated sample
and on the entire point process once the ball contains the support.
This suffices even for bounded continuous tests without local support.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3000000
variable {d : ℕ}

theorem restrict_laplace {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ)
    {f : Space d → ℝ} {s : Set (Space d)} (hs : Function.support f ⊆ s) :
    localIntegral (localize (ξ.restrict s)) f = localIntegral (localize ξ) f := by
  haveI := hl
  have hl' : IsLocallyFiniteMeasure (ξ.restrict s) := by
    constructor
    intro x
    exact ⟨Metric.closedBall x 1,Metric.closedBall_mem_nhds _ zero_lt_one,
      lt_of_le_of_lt (Measure.restrict_le_self _) (isCompact_closedBall _ _).measure_lt_top⟩
  simp only [localIntegral,localize_val hl,localize_val hl']
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    Classical.byContradiction fun h => hx (hs h)

theorem restrict_raw_laplace_limit (P : ℕ → Measure (Measure (Space d)))
    (Q : Measure (Measure (Space d)))
    (hl : ∀ n, ∀ᵐ ξ ∂P n, IsLocallyFiniteMeasure ξ)
    (s : ℕ → Set (Space d)) (hm : ∀ n, MeasurableSet (s n))
    (he : ∀ K : Set (Space d), IsCompact K → ∀ᶠ n in atTop, K ⊆ s n)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂(P n).map (fun ξ => ξ.restrict (s n))) atTop
        (𝓝 (∫ ξ, F ξ ∂Q)))
    (f : Space d → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => ∫ ξ, Real.exp (-localIntegral (localize ξ) f) ∂P n) atTop
      (𝓝 (∫ ξ, Real.exp (-localIntegral (localize ξ) f) ∂Q)) := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  let F (ξ : Measure (Space d)) := Real.exp (-localIntegral (localize ξ) f)
  have ht : Continuous (fun ξ : LocalConfig d => Real.exp (-localIntegral ξ f)) :=
    (local_integral_continuous hf hc).neg.rexp
  have hmF : Measurable F := ht.measurable.comp measurable_localize
  have htc : Continuous (fun ξ : LocalConfig d => F ξ.val) := by
    simp only [F,localize_config]
    exact ht
  have hb (ξ : Measure (Space d)) : |F ξ| ≤ 1 := by
    unfold F localIntegral
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (integral_nonneg hn)
  refine (hw F hmF htc ⟨1,hb⟩).congr' ?_
  filter_upwards [he (tsupport f) hc] with n hn'
  have hres : Measurable (fun ξ : Measure (Space d) => ξ.restrict (s n)) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [Measure.restrict_apply hB]
    exact Measure.measurable_coe (hB.inter (hm n))
  rw [integral_map hres.aemeasurable hmF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hl n] with ξ hξ
  exact congrArg (fun t : ℝ => Real.exp (-t))
    (restrict_laplace hξ (show Function.support f ⊆ s n from (subset_tsupport f).trans hn'))

theorem localized_raw_expectation (P : Measure (Measure (Space d)))
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    {F : Measure (Space d) → ℝ} (hc : Continuous (fun ξ : LocalConfig d => F ξ.val))
    [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)] :
    (∫ ξ : LocalConfig d, F ξ.val ∂P.map localize) = ∫ ξ, F ξ ∂P := by
  rw [integral_map measurable_localize.aemeasurable hc.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hl] with ξ hξ
  exact congrArg F (localize_val hξ)

theorem weak_from_expanding_restrictions (P : ℕ → Measure (Measure (Space d)))
    (Q : Measure (Measure (Space d))) [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (hl : ∀ n, ∀ᵐ ξ ∂P n, IsLocallyFiniteMeasure ξ)
    (hq : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    (s : ℕ → Set (Space d)) (hm : ∀ n, MeasurableSet (s n))
    (he : ∀ K : Set (Space d), IsCompact K → ∀ᶠ n in atTop, K ⊆ s n)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂(P n).map (fun ξ => ξ.restrict (s n))) atTop
        (𝓝 (∫ ξ, F ξ ∂Q))) :
    ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q)) := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  let B (n : ℕ) : ProbabilityMeasure (Measure (Space d)) := ⟨P n,inferInstance⟩
  let A : ProbabilityMeasure (Measure (Space d)) := ⟨Q,inferInstance⟩
  have hlim := weak_from_random_configurations (Ξ := fun _ => Measure (Space d)) A B localize
    (fun _ => localize) measurable_localize (fun _ => measurable_localize)
    (restrict_raw_laplace_limit P Q hl s hm he hw)
  rintro F _ hc ⟨M,hM⟩
  let G : BoundedContinuousFunction (LocalConfig d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun ξ => F ξ.val) hc M
      (fun ξ => by rw [Real.norm_eq_abs]; exact hM ξ.val)
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim G
  change Tendsto (fun n => ∫ ξ : LocalConfig d, F ξ.val ∂(P n).map localize) atTop
    (𝓝 (∫ ξ : LocalConfig d, F ξ.val ∂Q.map localize)) at hg
  rw [localized_raw_expectation Q hq hc] at hg
  exact hg.congr' (Eventually.of_forall fun n => localized_raw_expectation _ (hl n) hc)

#print axioms localized_raw_expectation
#print axioms weak_from_expanding_restrictions
#print axioms restrict_laplace
#print axioms restrict_raw_laplace_limit
end Paper2.Period
