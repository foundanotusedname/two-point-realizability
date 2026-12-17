import Pilot.Paper2Full.PeriodBorelCount
import Pilot.Paper2Full.PeriodObservationLaw
import Pilot.Paper2Full.PeriodLawCube

/-! Countably many nonnegative bounded cylinder functions determine a
law of locally finite measures. Equality is on the original evaluation
sigma algebra, including all Borel counting events. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Period
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2900000
variable {I : Type} [Countable I] {d : ℕ}

theorem compact_cube_law {P Q : Measure (CompactCube I)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (he : ∀ s : List I, (∫ x, coordinateProduct s x ∂P) = ∫ x, coordinateProduct s x ∂Q) : P = Q := by
  let p : ProbabilityMeasure (CompactCube I) := ⟨P,inferInstance⟩
  let q : ProbabilityMeasure (CompactCube I) := ⟨Q,inferInstance⟩
  have ht : Tendsto (fun _ : ℕ => p) atTop (𝓝 q) := by
    apply law_from_products (e:=id) Topology.IsInducing.id
    intro s
    change Tendsto (fun _ : ℕ => ∫ x, coordinateProduct s x ∂P) atTop
      (𝓝 (∫ x, coordinateProduct s x ∂Q))
    rw [he s]
    exact tendsto_const_nhds
  have hp : p = q := tendsto_nhds_unique tendsto_const_nhds ht
  exact congrArg (fun r : ProbabilityMeasure (CompactCube I) => (r : Measure (CompactCube I))) hp

theorem localized_products_determine [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]
    {e : LocalConfig d → CompactCube I} (he : Topology.IsInducing e)
    {P Q : Measure (Measure (Space d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) (hq : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    (h : ∀ s : List I, (∫ ξ, coordinateProduct s (e (localize ξ)) ∂P) =
      ∫ ξ, coordinateProduct s (e (localize ξ)) ∂Q) : P = Q := by
  have hm := measurable_localize (d:=d)
  have ht := he.continuous.measurable
  have hE := ht.comp hm
  haveI := isProbabilityMeasure_map hE.aemeasurable (μ := P)
  haveI := isProbabilityMeasure_map hE.aemeasurable (μ := Q)
  have heq : P.map (e ∘ localize) = Q.map (e ∘ localize) := by
    apply compact_cube_law
    intro s
    have hs := (coordinateProduct s).continuous.measurable.aestronglyMeasurable
      (μ := P.map (e ∘ localize))
    rw [integral_map hE.aemeasurable hs,
      integral_map hE.aemeasurable (coordinateProduct s).continuous.measurable.aestronglyMeasurable]
    exact h s
  rw [← Measure.map_map ht hm,← Measure.map_map ht hm] at heq
  haveI := isProbabilityMeasure_map hm.aemeasurable (μ:=P)
  haveI := isProbabilityMeasure_map hm.aemeasurable (μ:=Q)
  have hu : P.map localize = Q.map localize := by
    refine ext_of_generate_finite {s : Set (LocalConfig d) | IsOpen s}
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_
    · intro U hU
      obtain ⟨V,hV,rfl⟩ := he.isOpen_iff.mp hU
      rw [← Measure.map_apply ht hV.measurableSet,← Measure.map_apply ht hV.measurableSet,heq]
    · simp
  have hv : Measurable (fun ξ : LocalConfig d => ξ.val) := measurable_config_val
  have hr (R : Measure (Measure (Space d))) (hl : ∀ᵐ ξ ∂ R, IsLocallyFiniteMeasure ξ) :
      (R.map localize).map (fun ξ => ξ.val) = R := by
    rw [Measure.map_map hv hm]
    refine Eq.trans (Measure.map_congr ?_) Measure.map_id
    filter_upwards [hl] with ξ hξ
    exact localize_val hξ
  exact (hr P hp).symm.trans ((congrArg (fun R : Measure (LocalConfig d) =>
    R.map (fun ξ => ξ.val)) hu).trans (hr Q hq))

#print axioms compact_cube_law
#print axioms localized_products_determine
end Paper2.Selection
end
