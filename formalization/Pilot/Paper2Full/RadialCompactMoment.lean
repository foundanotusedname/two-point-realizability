import Pilot.Paper2Full.RadialCover
import Pilot.Paper2Full.RadialAveraged

/-! Passing the uniform fourth moment estimate to the observed laws. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem ball_moment_observed (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hM : 0 < M) (P : Measure (Box (Space d))) [IsProbabilityMeasure P]
    {r : ℝ} {C : ℝ≥0∞} (hb : ∀ a : Space d,
      (∫⁻ x, (localN (ball a r) x.2 : ℝ≥0∞)^4 ∂P) ≤ C) (a : Space d) :
    (∫⁻ ξ, (ξ (ball a r))^4 ∂observedLaw A M P) ≤ C := by
  haveI := uniformOrigin_probability A ha hM
  have hf : Measurable (fun ξ : Measure (Space d) => (ξ (ball a r))^4) :=
    (Measure.measurable_coe measurableSet_ball).pow_const _
  have hpair : Measurable (fun p : Space d × Box (Space d) => (fromOrigin p.1 p.2 (ball a r))^4) :=
    hf.comp fromOrigin_measurable
  rw [observedLaw,lintegral_map hf fromOrigin_measurable]
  change (∫⁻ p : Space d × Box (Space d), (fromOrigin p.1 p.2 (ball a r))^4 ∂(uniformOrigin A M).prod P) ≤ C
  rw [lintegral_prod _ hpair.aemeasurable]
  refine le_trans (b := ∫⁻ _ : Space d, C ∂uniformOrigin A M) ?_ (by simp)
  apply lintegral_mono
  intro y
  change (∫⁻ x, (fromOrigin y x (ball a r))^4 ∂P) ≤ C
  simp_rw [view_ball]
  exact hb _

theorem uniform_compact_fourth {K : Set (Space d)} (hk : IsCompact K)
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hc : C ≠ ∞) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (A : Matrix (Fin d) (Fin d) ℝ), IsUnit A.det →
    ∀ M : ℕ, 0 < M → ∀ (P : Measure (Box (Space d))) [IsProbabilityMeasure P],
    (∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2 : ℝ≥0∞)^4 ∂P) ≤ C) →
    (∫⁻ ξ, (ξ K)^4 ∂observedLaw A M P) ≤ B := by
  obtain ⟨s,hs⟩ := compact_view_bound hk hr
  refine ⟨(s.card:ℝ≥0∞)^4 * ∑ _a ∈ s, C,ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    (ENNReal.sum_ne_top.mpr (fun _ _ => hc)),?_⟩
  intro A ha M hM P hp hb
  haveI : IsProbabilityMeasure P := hp
  haveI := uniformOrigin_probability A ha hM
  let Q := observedLaw A M P
  let G (a : Space d) (ξ : Measure (Space d)) := (ξ (ball a r))^4
  have mg (a : Space d) : Measurable (G a) := (Measure.measurable_coe measurableSet_ball).pow_const _
  have h : ∀ᵐ ξ ∂Q, (ξ K)^4 ≤ (s.card:ℝ≥0∞)^4 * ∑ a ∈ s, G a ξ := by
    have he : MeasurableSet {ξ : Measure (Space d) | (ξ K)^4 ≤ (s.card:ℝ≥0∞)^4 * ∑ a ∈ s, G a ξ} :=
      measurableSet_le ((Measure.measurable_coe hk.measurableSet).pow_const _)
        (measurable_const.mul (Finset.measurable_sum s (fun a _ => mg a)))
    exact (ae_map_iff fromOrigin_measurable.aemeasurable he).mpr (ae_of_all _ fun p => hs p.1 p.2)
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _) : (s.card:ℝ≥0∞)^4 ≠ ∞),
    lintegral_finset_sum _ (fun a _ => mg a)]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum (fun a _ => ball_moment_observed A ha hM P hb a))

#print axioms ball_moment_observed
#print axioms uniform_compact_fourth
end Paper2.Selection
end
