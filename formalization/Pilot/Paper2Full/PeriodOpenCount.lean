import Pilot.Paper2Full.PeriodLocalTest

/-! Openness of a strict lower bound on the count of an open window. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2900000
variable {d : ℕ}

theorem test_lower_mass {K U : Set (Space d)} (hk : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ F : LocalConfig d → ℝ≥0∞, Continuous F ∧ ∀ ξ, ξ.val K ≤ F ξ ∧ F ξ ≤ ξ.val U := by
  obtain ⟨H,hH,hzero,hs,hp⟩ := exists_continuous_one_zero_of_isCompact hk hu.isClosed_compl
    (disjoint_compl_right.mono_left hku)
  let F (ξ : LocalConfig d) := ENNReal.ofReal (localIntegral ξ H)
  refine ⟨F,ENNReal.continuous_ofReal.comp (local_integral_continuous H.continuous hs),?_⟩
  intro ξ
  have he : F ξ = ∫⁻ x, ENNReal.ofReal (H x) ∂ξ.val := by
    exact ofReal_integral_eq_lintegral_ofReal (local_test_integrable ξ H.continuous hs)
      (ae_of_all _ fun x => (hp x).1)
  rw [he,← lintegral_indicator_one hk.measurableSet,← lintegral_indicator_one hu.measurableSet]
  constructor
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · have hone : H x = (1 : ℝ) := hH hx
      simp [hx,hone]
    · simp [hx]
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      simpa using ENNReal.ofReal_le_ofReal (hp x).2
    · have h0 : H x = (0 : ℝ) := hzero (show x ∈ Uᶜ from hx)
      simp [hx,h0]

theorem open_count_lowerSemicontinuous {U : Set (Space d)} (hu : IsOpen U) :
    LowerSemicontinuous (fun ξ : LocalConfig d => ξ.val U) := by
  intro ξ b hb
  haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
  change b < ξ.val U at hb
  obtain ⟨K,hku,hk,hb⟩ := hu.exists_lt_isCompact hb
  obtain ⟨F,hF,h⟩ := test_lower_mass hk hu hku
  have ht : b < F ξ := hb.trans_le (h ξ).1
  filter_upwards [hF.continuousAt.eventually (lt_mem_nhds ht)] with η hη
  exact lt_of_lt_of_le hη (h η).2

#print axioms test_lower_mass
#print axioms open_count_lowerSemicontinuous
end Paper2.Period
