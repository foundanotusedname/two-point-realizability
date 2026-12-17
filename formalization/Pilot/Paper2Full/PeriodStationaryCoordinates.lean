import Pilot.Paper2Full.PeriodCountingLaw

/-! Stationarity of the raw Euclidean counting law passes to coordinate counts. -/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem push_coordinate_config (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite) :
    (coordinateConfig X hx).val.map (EuclideanSpace.equiv (Fin d) ℝ) = Measure.count.restrict X := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hm := e.continuous.measurable
  have hc := locally_countable (euclidean_finite X hx)
  change (Measure.count.restrict (e ⁻¹' X)).map e = _
  have he : e '' (e ⁻¹' X) = X := image_preimage_eq X e.surjective
  ext A hA
  rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),Measure.restrict_apply hA,
    inter_comm _ (e ⁻¹' X),inter_comm A,Measure.count_apply (hc.measurableSet.inter (hm hA)),
    Measure.count_apply ((locally_countable hx).measurableSet.inter hA),← e.injective.encard_image,
    image_inter_preimage,he]

theorem coordinate_stationary (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hm : Measurable (fun z => (coordinateConfig (X z) (hx z)).val))
    (hp : ∀ w : Space d, (μ.map (fun z => (coordinateConfig (X z) (hx z)).val)).map
      (fun ξ => ξ.map (fun y => w+y)) = μ.map (fun z => (coordinateConfig (X z) (hx z)).val)) :
    Measurable (fun z => Measure.count.restrict (X z)) ∧
    ∀ v : Fin d → ℝ, μ.map (fun z => (Measure.count.restrict (X z)).map (v + ·)) =
      μ.map (fun z => Measure.count.restrict (X z)) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let Z (z : Ω) := (coordinateConfig (X z) (hx z)).val
  let R (ξ : Measure (Space d)) := ξ.map e
  have hr : Measurable R := Measure.measurable_map _ e.continuous.measurable
  have hZ : Measurable Z := hm
  have he : (fun z => Measure.count.restrict (X z)) = R ∘ Z :=
    funext fun z => (push_coordinate_config (X z) (hx z)).symm
  have hc : Measurable (fun z => Measure.count.restrict (X z)) := by rw [he]; exact hr.comp hZ
  refine ⟨hc,?_⟩
  intro v
  let s (x : Space d) := e.symm v + x
  let t (x : Fin d → ℝ) := v + x
  have hs : Measurable s := measurable_const.add measurable_id
  have ht : Measurable t := measurable_const.add measurable_id
  let S (ξ : Measure (Space d)) := ξ.map s
  let T (ξ : Measure (Fin d → ℝ)) := ξ.map t
  have hS : Measurable S := Measure.measurable_map _ hs
  have hcomm : T ∘ R = R ∘ S := by
    funext ξ
    change (ξ.map e).map t = (ξ.map s).map e
    rw [Measure.map_map ht e.continuous.measurable,Measure.map_map e.continuous.measurable hs]
    have hh : t ∘ e = e ∘ s := by
      funext x
      simp only [Function.comp_apply,t,s,map_add,e.apply_symm_apply]
    rw [hh]
  change μ.map (T ∘ (fun z => Measure.count.restrict (X z))) = _
  rw [he,← Function.comp_assoc,hcomm,Function.comp_assoc,← Measure.map_map hr (hS.comp hZ),
    ← Measure.map_map hS hZ,← Measure.map_map hr hZ]
  have h : (μ.map Z).map S = μ.map Z := hp (e.symm v)
  rw [h]

#print axioms push_coordinate_config
#print axioms coordinate_stationary
end Paper2.Period
