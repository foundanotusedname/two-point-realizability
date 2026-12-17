import Pilot.Paper2Full.RadialMarkedLaws
import Pilot.Paper2Full.PeriodBorelCount
import Pilot.Paper2Full.PeriodObservationLaw

/-! Equality on bounded continuous nonnegative tests identifies finite
weighted laws, without dividing by the expected number of points. In
particular the argument applies even to a window of zero volume. -/
open Set MeasureTheory Filter Paper3.PoissonMarked Paper2.WindowGNZ Paper2.Period
open scoped ENNReal NNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3800000
variable {d : ℕ}

theorem local_finite_test_ext [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]
    {P Q : Measure (LocalConfig d)} [IsFiniteMeasure P]
    (h : ∀ H : LocalConfig d → ℝ≥0∞, Measurable H →
      Continuous (fun ξ => (H ξ).toReal) → (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ ξ, H ξ ≤ B) →
      (∫⁻ ξ, H ξ ∂P) = ∫⁻ ξ, H ξ ∂Q) : P = Q := by
  obtain ⟨_,e,_,_,he⟩ := laplace_inducing d
  have hm := he.continuous.measurable
  have heq : P.map e = Q.map e := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    have hf : Measurable (fun x => (f x : ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map hf hm,lintegral_map hf hm]
    refine h (fun ξ => (f (e ξ) : ℝ≥0∞)) (hf.comp hm) ?_ ?_
    · simp only [ENNReal.coe_toReal]
      exact NNReal.continuous_coe.comp (f.continuous.comp he.continuous)
    · obtain ⟨B,hB⟩ := (isCompact_range f.continuous).bddAbove
      exact ⟨(B:ℝ≥0∞),ENNReal.coe_ne_top,fun ξ => ENNReal.coe_le_coe.mpr (hB ⟨e ξ,rfl⟩)⟩
  apply ext_of_generate_finite _ ?_ isPiSystem_isOpen
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := he.isOpen_iff.mp hU
    rw [← Measure.map_apply hm hV.measurableSet,← Measure.map_apply hm hV.measurableSet,heq]
  · simpa using h (fun _ => 1) measurable_const continuous_const ⟨1,ENNReal.one_ne_top,fun _ => le_rfl⟩
  · exact BorelSpace.measurable_eq

theorem finite_test_ext {P Q : Measure (Measure (Space d))} [IsFiniteMeasure P]
    (hp : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) (hq : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    (h : ∀ H : Measure (Space d) → ℝ≥0∞, Measurable H →
      Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal) →
      (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ ξ, H ξ ≤ B) → (∫⁻ ξ, H ξ ∂P) = ∫⁻ ξ, H ξ ∂Q) : P = Q := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  have hm := measurable_localize (d:=d)
  have he : P.map localize = Q.map localize := by
    apply local_finite_test_ext
    rintro H hh hc ⟨B,hB,hb⟩
    rw [lintegral_map hh hm,lintegral_map hh hm]
    refine h (fun ξ => H (localize ξ)) (hh.comp hm) ?_ ⟨B,hB,fun _ => hb _⟩
    simp only [localize_config]
    exact hc
  have hv : Measurable (fun ξ : LocalConfig d => ξ.val) := measurable_config_val
  have ht := congrArg (fun M : Measure (LocalConfig d) => M.map (fun ξ => ξ.val)) he
  change (P.map localize).map (fun ξ => ξ.val) = (Q.map localize).map (fun ξ => ξ.val) at ht
  rw [Measure.map_map hv hm,Measure.map_map hv hm] at ht
  calc
    P = P.map id := Measure.map_id.symm
    _ = P.map ((fun ξ : LocalConfig d => ξ.val) ∘ localize) := by
      apply Measure.map_congr
      filter_upwards [hp] with ξ hξ
      exact (localize_val hξ).symm
    _ = Q.map ((fun ξ : LocalConfig d => ξ.val) ∘ localize) := ht
    _ = Q.map id := by
      apply Measure.map_congr
      filter_upwards [hq] with ξ hξ
      exact localize_val hξ
    _ = Q := Measure.map_id

#print axioms local_finite_test_ext
#print axioms finite_test_ext
end Paper2.Selection
end
