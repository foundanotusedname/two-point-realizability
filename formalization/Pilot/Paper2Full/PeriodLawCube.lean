import Pilot.Paper2Full.PeriodCoordinates
import Pilot.Paper2Full.PeriodCompact
import Pilot.Paper2Full.PeriodPullback

/-!
# Weak convergence from finite products of countable exponential coordinates

Repeated coordinates are allowed in the lists. Cylinder monomials separate
points of the compact cube, including points outside the image of the law.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2600000
variable {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

def coordinateProduct (s : List I) : C(CompactCube I,ℝ) :=
  ⟨fun y => (s.map (fun i => (y i).val)).prod,by
    induction s with
    | nil => simp only [List.map_nil,List.prod_nil]; exact continuous_const
    | cons i s ih =>
        simp only [List.map_cons,List.prod_cons]
        exact (continuous_subtype_val.comp (continuous_apply i)).mul ih⟩

theorem law_from_products [Countable I] {e : X → CompactCube I} (he : Topology.IsInducing e)
    (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (h : ∀ s : List I, Tendsto (fun n => ∫ x, coordinateProduct s (e x) ∂(ν n : Measure X)) atTop
      (𝓝 (∫ x, coordinateProduct s (e x) ∂(μ : Measure X)))) : Tendsto ν atTop (𝓝 μ) := by
  have h1 : ∃ s : List I, coordinateProduct s = 1 := by
    refine ⟨[],?_⟩
    ext y
    simp [coordinateProduct]
  have hm (s t : List I) : ∃ r, coordinateProduct s * coordinateProduct t = coordinateProduct r := by
    refine ⟨s ++ t,?_⟩
    ext y
    simp [coordinateProduct]
  have hs (x y : CompactCube I) (hxy : x ≠ y) : ∃ s, coordinateProduct s x ≠ coordinateProduct s y := by
    by_contra! hsame
    apply hxy
    funext i
    exact Subtype.ext (by simpa [coordinateProduct] using hsame [i])
  have heq (s : List I) (p : ProbabilityMeasure X) :
      (∫ z, coordinateProduct s z ∂(p.map he.continuous.measurable.aemeasurable : Measure (CompactCube I))) =
      ∫ x, coordinateProduct s (e x) ∂(p : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map he.continuous.measurable.aemeasurable
      (coordinateProduct s).continuous.measurable.aestronglyMeasurable
  apply pullback_law he μ ν
  apply compact_determining coordinateProduct h1 hm hs
  intro s
  simp only [heq]
  exact h s

#print axioms coordinateProduct
#print axioms law_from_products

end Paper2.Period
