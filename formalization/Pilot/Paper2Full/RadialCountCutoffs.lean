import Pilot.Paper3Full.PoissonLocal
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic

/-! A single family of local count bounds simultaneously controls every
law in a family. No independence between the observation regions is needed. -/
open Set Metric MeasureTheory Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1400000
variable {d : ℕ}

theorem fourth_threshold {C δ : ℝ≥0∞} (hc : C ≠ ∞) (hd : 0 < δ) (hf : δ ≠ ∞) :
    ∃ n : ℕ, 0 < n ∧ C / (n:ℝ≥0∞)^4 ≤ δ := by
  have ht : C / δ ≠ ∞ := by simp [ENNReal.div_eq_top,hc,hd.ne']
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  have hpos : 0 < (n:ℝ≥0∞) := lt_of_le_of_lt bot_le hn
  have hp : 0 < n := by exact_mod_cast hpos
  have hpow : n ≤ n^4 := by
    have h1 : 1 ≤ n := hp
    exact le_self_pow₀ h1 (by decide)
  refine ⟨n,hp,(ENNReal.div_le_iff (pow_ne_zero 4 hpos.ne') (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))).mpr ?_⟩
  apply (ENNReal.div_le_iff' hd.ne' hf).mp
  exact hn.le.trans (by exact_mod_cast hpow)

theorem count_cutoffs {ι : Type} (Q : ι → Measure (Measure (Space d)))
    (K : ℕ → Set (Space d)) (hk : ∀ n, MeasurableSet (K n))
    (hb : ∀ n, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, (∫⁻ ξ, (ξ (K n))^4 ∂Q i) ≤ C)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ L : ℕ → ℕ, (∀ n, 0 < L n) ∧
      MeasurableSet {ξ : Measure (Space d) | ∀ n, ξ (K n) < (L n:ℝ≥0∞)} ∧
      ∀ i, Q i {ξ | ∀ n, ξ (K n) < (L n:ℝ≥0∞)}ᶜ < ε := by
  obtain ⟨δ,hd,hs⟩ := ENNReal.exists_pos_sum_of_countable he ℕ
  choose C hc hC using hb
  choose L hL hu using fun n => fourth_threshold (hc n) (ENNReal.coe_pos.mpr (hd n)) ENNReal.coe_ne_top
  refine ⟨L,hL,?_,?_⟩
  · rw [setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_lt (Measure.measurable_coe (hk n)) measurable_const
  intro i
  let E (n : ℕ) := {ξ : Measure (Space d) | (L n : ℝ≥0∞)^4 ≤ (ξ (K n))^4}
  have hsub : {ξ : Measure (Space d) | ∀ n, ξ (K n) < (L n:ℝ≥0∞)}ᶜ ⊆ ⋃ n, E n := by
    intro ξ hx
    change ¬ ∀ n, ξ (K n) < (L n:ℝ≥0∞) at hx
    obtain ⟨n,hn⟩ := not_forall.mp hx
    refine mem_iUnion.mpr ⟨n,?_⟩
    change (L n : ℝ≥0∞)^4 ≤ (ξ (K n))^4
    have := le_of_not_gt hn
    gcongr
  refine lt_of_le_of_lt ((measure_mono hsub).trans ((measure_iUnion_le E).trans ?_)) hs
  apply ENNReal.tsum_le_tsum
  intro n
  have hpos : 0 < (L n:ℝ≥0∞) := by exact_mod_cast hL n
  have hm : Measurable (fun ξ : Measure (Space d) => (ξ (K n))^4) :=
    (Measure.measurable_coe (hk n)).pow_const _
  have ht : (L n:ℝ≥0∞)^4 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  refine (meas_ge_le_lintegral_div (μ:=Q i) hm.aemeasurable (pow_ne_zero 4 hpos.ne') ht).trans ?_
  exact (ENNReal.div_le_iff (pow_ne_zero 4 hpos.ne') ht).mpr ((hC n i).trans
    ((ENNReal.div_le_iff (pow_ne_zero 4 hpos.ne') ht).mp (hu n)))

#print axioms fourth_threshold
#print axioms count_cutoffs
end Paper2.Selection
end
