import Pilot.Paper2Full.PeriodCountingLaw

/-! Push a stationary set process to the Euclidean counting law. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
theorem translated_coordinate_count (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (U : (Fin d → ℝ) → Ω → Ω)
    (ht : ∀ v z y, y ∈ X (U v z) ↔ v + y ∈ X z) (w : Space d) (z : Ω) :
    ((coordinateConfig (X z) (hx z)).val.map (fun y => w+y)) =
      (coordinateConfig (X (U (-(EuclideanSpace.equiv (Fin d) ℝ w)) z))
        (hx (U (-(EuclideanSpace.equiv (Fin d) ℝ w)) z))).val := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let f := fun y : Space d => w + y
  let A := e ⁻¹' X z
  let B := e ⁻¹' X (U (-(e w)) z)
  have hm : Measurable f := measurable_const.add measurable_id
  have hi : Function.Injective f := fun _ _ h => add_left_cancel h
  have hc : A.Countable := locally_countable (euclidean_finite (X z) (hx z))
  have he : f '' A = B := by
    ext y
    change y ∈ f '' A ↔ e y ∈ X (U (-(e w)) z)
    rw [ht]
    constructor
    · rintro ⟨x,hx',rfl⟩
      simp only [f,map_add,neg_add_cancel_left]
      exact hx'
    · intro h
      refine ⟨-w + y,?_,add_neg_cancel_left _ _⟩
      change e (-w + y) ∈ X z
      rwa [map_add,map_neg]
  change (Measure.count.restrict A).map f = Measure.count.restrict B
  rw [← he]
  ext C hC
  rw [Measure.map_apply hm hC,Measure.restrict_apply (hm hC),Measure.restrict_apply hC,
    inter_comm _ A,inter_comm C,Measure.count_apply (hc.measurableSet.inter (hm hC)),
    Measure.count_apply ((hc.image f).measurableSet.inter hC),← image_inter_preimage,
    hi.encard_image]

theorem coordinate_law_translation (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hm : Measurable (fun z => (coordinateConfig (X z) (hx z)).val))
    (U : (Fin d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (U v) μ μ)
    (ht : ∀ v z y, y ∈ X (U v z) ↔ v + y ∈ X z) (w : Space d) :
    (μ.map (fun z => (coordinateConfig (X z) (hx z)).val)).map (fun ξ => ξ.map (fun y => w+y)) =
      μ.map (fun z => (coordinateConfig (X z) (hx z)).val) := by
  let v := -(EuclideanSpace.equiv (Fin d) ℝ w)
  let Z := fun z => (coordinateConfig (X z) (hx z)).val
  let S := fun ξ : Measure (Space d) => ξ.map (fun y => w+y)
  have hs : Measurable S := Measure.measurable_map _ (measurable_const.add measurable_id)
  have he : S ∘ Z = Z ∘ (U v) := funext (translated_coordinate_count X hx U ht w)
  change (μ.map Z).map S = μ.map Z
  rw [Measure.map_map hs hm,he,← Measure.map_map hm (hp v).measurable,(hp v).map_eq]

#print axioms translated_coordinate_count
#print axioms coordinate_law_translation
end Paper2.Period
