import Pilot.Paper2Full.RadialInsertionContinuity
import Pilot.Paper2Full.RadialInsertionBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The proposal side of GNZ converges on every bounded measurable
window. The configuration law varies with the box, the spatial reference
measure is fixed, and the repulsive factor is at most one. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.WindowGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3000000
variable {d : ℕ}

theorem bounded_toReal_integral {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : X → ℝ≥0∞} (hf : Measurable F) {B : ℝ≥0∞} (ht : B ≠ ∞) (hb : ∀ x, F x ≤ B) :
    ENNReal.ofReal (∫ x, (F x).toReal ∂μ) = ∫⁻ x, F x ∂μ := by
  have hi : Integrable (fun x => (F x).toReal) μ := (integrable_const B.toReal).mono'
    hf.ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ht (hb x))
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun x => ENNReal.ofReal_toReal (ne_top_of_le_ne_top ht (hb x))

theorem bounded_lintegral_limit (P : ℕ → Measure (Measure (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q)))
    {F : Measure (Space d) → ℝ≥0∞} (hf : Measurable F)
    (hc : Continuous (fun ξ : LocalConfig d => (F ξ.val).toReal))
    {B : ℝ≥0∞} (ht : B ≠ ∞) (hb : ∀ ξ, F ξ ≤ B) :
    Tendsto (fun n => ∫⁻ ξ, F ξ ∂P n) atTop (𝓝 (∫⁻ ξ, F ξ ∂Q)) := by
  have hm (ξ : Measure (Space d)) : |(F ξ).toReal| ≤ B.toReal := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ht (hb ξ)
  have h := (ENNReal.continuous_ofReal.tendsto _).comp (hw _ hf.ennreal_toReal hc ⟨_,hm⟩)
  simp only [Function.comp_def,bounded_toReal_integral _ hf ht hb] at h
  exact h

theorem proposal_continuous (z : ℝ≥0∞) {v : Space d → ℝ} (hv : Continuous v)
    (hs : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y) (a : Space d)
    {H : Measure (Space d) → ℝ≥0∞} (hc : Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal)) :
    Continuous (fun ξ : LocalConfig d => (proposal z v H a ξ.val).toReal) := by
  simp only [proposal,ENNReal.toReal_mul]
  exact (continuous_const.mul (rateField_continuous hv hs hn a)).mul (hc.comp (withAtom_continuous a))

theorem proposal_expectation_meas (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) (z : ℝ≥0∞) {v : Space d → ℝ}
    (hv : Continuous v) {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    Measurable (fun a => ∫⁻ ξ, proposal z v H a ξ ∂P) := by
  have hp : Measurable (Function.uncurry (fun x y : Space d => ENNReal.ofReal (v (x-y)))) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  obtain ⟨V,hV,eV⟩ := field_version hp (q:=fun _ _ => 0) measurable_const
  let F (p : Space d × Measure (Space d)) := z * V (p.2,p.1) * H (p.2 + Measure.dirac p.1)
  have hm : Measurable F := (measurable_const.mul (hV.comp (measurable_snd.prodMk measurable_fst))).mul
    (hh.comp (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)))
  have he : (fun a => ∫⁻ ξ, proposal z v H a ξ ∂P) = fun a => ∫⁻ ξ, F (a,ξ) ∂P := by
    funext a
    apply lintegral_congr_ae
    filter_upwards [hl] with ξ hξ
    change z * rateField v ξ a * H (ξ + Measure.dirac a) = z * V (ξ,a) * H (ξ + Measure.dirac a)
    rw [eV ξ hξ a]
    rfl
  rw [he]
  exact hm.lintegral_prod_right' (ν:=P)

theorem proposal_limit (P : ℕ → Measure (Measure (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hl : ∀ n, ∀ᵐ ξ ∂P n, IsLocallyFiniteMeasure ξ)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q)))
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hs : HasCompactSupport v) (hn : ∀ y, 0 ≤ v y) {s : Set (Space d)} (ht : volume s ≠ ∞)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H)
    (hc : Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ ξ, H ξ ≤ C) :
    Tendsto (fun n => ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂P n) atTop
      (𝓝 (∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂Q)) := by
  have hfin := ENNReal.mul_ne_top hz hC
  refine tendsto_lintegral_of_dominated_convergence (fun _ => z * C)
    (fun n => proposal_expectation_meas (P n) (hl n) z hv hh) ?_ ?_ ?_
  · intro n
    refine ae_of_all _ fun a => (lintegral_mono (proposal_bound z v hb a)).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hfin ht
  · refine ae_of_all _ fun a => bounded_lintegral_limit P Q hw ?_
      (proposal_continuous z hv hs hn a hc) hfin (proposal_bound z v hb a)
    exact (measurable_const.mul (window_field_measurable hv a)).mul
      (hh.comp (measurable_id.add measurable_const))

#print axioms bounded_toReal_integral
#print axioms bounded_lintegral_limit
#print axioms proposal_continuous
#print axioms proposal_expectation_meas
#print axioms proposal_limit
end Paper2.Selection
end
