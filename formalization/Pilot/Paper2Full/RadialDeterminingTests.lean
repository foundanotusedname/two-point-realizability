import Pilot.Paper2Full.RadialLawCoordinates
import Pilot.Paper2Full.RadialProposalLimit

/-! Bounded nonnegative determining tests with a common upper bound.
For locally finite configurations these are the products of Laplace
coordinates used to embed the vague topology into a compact cube. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Period
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3200000
variable {I : Type} {d : ℕ}

theorem coordinate_product_range (s : List I) (x : CompactCube I) :
    coordinateProduct s x ∈ Icc (0:ℝ) 1 := by
  induction s with
  | nil => simp [coordinateProduct]
  | cons i s ih =>
    change (x i).val * coordinateProduct s x ∈ Icc (0:ℝ) 1
    exact ⟨mul_nonneg (x i).property.1 ih.1,
      (mul_le_mul (x i).property.2 ih.2 ih.1 zero_le_one).trans_eq (one_mul _)⟩

theorem determining_vague_tests (d : ℕ) :
    ∃ F : List CoordinateIndex → Measure (Space d) → ℝ≥0∞,
    (∀ j, Measurable (F j) ∧ Continuous (fun ξ : LocalConfig d => (F j ξ.val).toReal) ∧
      ∀ ξ, F j ξ ≤ 1) ∧
    ∀ P Q : Measure (Measure (Space d)), IsProbabilityMeasure P → IsProbabilityMeasure Q →
      (∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) → (∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ) →
      (∀ j, (∫⁻ ξ, F j ξ ∂P) = ∫⁻ ξ, F j ξ ∂Q) → P = Q := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  obtain ⟨_,e,_,_,he⟩ := laplace_inducing d
  let f := fun s (ξ : Measure (Space d)) => coordinateProduct s (e (localize ξ))
  let F := fun s ξ => ENNReal.ofReal (f s ξ)
  have hm (s) : Measurable (F s) :=
    ((coordinateProduct s).continuous.measurable.comp
      (he.continuous.measurable.comp measurable_localize)).ennreal_ofReal
  have h0 (s ξ) : 0 ≤ f s ξ := (coordinate_product_range s _).1
  have hb (s ξ) : F s ξ ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (coordinate_product_range s (e (localize ξ))).2
  have hr (s ξ) : (F s ξ).toReal = f s ξ := ENNReal.toReal_ofReal (h0 s ξ)
  refine ⟨F,fun s => ⟨hm s,?_,hb s⟩,?_⟩
  · simp only [hr,f,localize_config]
    exact (coordinateProduct s).continuous.comp he.continuous
  intro P Q hP hQ hp hq heq
  haveI : IsProbabilityMeasure P := hP
  haveI : IsProbabilityMeasure Q := hQ
  apply localized_products_determine he hp hq
  intro s
  have hw (R : Measure (Measure (Space d))) [IsProbabilityMeasure R] :
      (∫ ξ, f s ξ ∂ R) = (∫⁻ ξ, F s ξ ∂ R).toReal := by
    rw [← bounded_toReal_integral R (hm s) ENNReal.one_ne_top (hb s)]
    simp only [hr,ENNReal.toReal_ofReal (integral_nonneg (h0 s))]
  exact (hw P).trans ((congrArg ENNReal.toReal (heq s)).trans (hw Q).symm)

#print axioms coordinate_product_range
#print axioms determining_vague_tests
end Paper2.Selection
end
