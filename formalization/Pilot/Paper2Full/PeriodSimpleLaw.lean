import Pilot.Paper2Full.PeriodUnitAtoms
import Pilot.Paper2Full.PeriodObservationLaw
import Pilot.Paper2Full.PeriodCountingLaw

/-! Simplicity is measurable for a locally finite random measure.
The integral detecting non-unit atoms works also for measures with a diffuse part. -/
open MeasureTheory Set Paper2.WindowGNZ Paper2.PairProcess Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3000000
variable {d : ℕ}

theorem measurable_simple_locus (d : ℕ) :
    MeasurableSet {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ ∧
      ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S} := by
  obtain ⟨V,hV,he⟩ := singleton_version d
  let G (ξ : Measure (Space d)) (a : Space d) : ℝ≥0∞ := if V (a,ξ) = 1 then 0 else 1
  have hg : Measurable (Function.uncurry G) := Measurable.ite
    ((hV.comp (measurable_swap (α:=Measure (Space d)) (β:=Space d))) (measurableSet_singleton 1))
    measurable_const measurable_const
  obtain ⟨F,hF,ef⟩ := measurable_version (Z:=@id (Measure (Space d))) measurable_id (f:=G) hg
  have eqset : {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ ∧
      ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S} =
      {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} ∩ F ⁻¹' {0} := by
    ext ξ
    change (IsLocallyFiniteMeasure ξ ∧ _) ↔ IsLocallyFiniteMeasure ξ ∧ F ξ = 0
    apply and_congr_right
    intro hl
    have hm : Measurable (G ξ) := hg.comp (measurable_const.prodMk measurable_id)
    have hi : F ξ = ∫⁻ a, G ξ a ∂ξ := ef ξ hl
    rw [hi,lintegral_eq_zero_iff hm]
    constructor
    · rintro ⟨S,hS,hξ⟩
      have hs : ∀ᵐ a ∂ξ, a ∈ S := by rw [hξ]; exact ae_restrict_mem hS.measurableSet
      filter_upwards [hs] with a ha
      have ha1 : ξ {a} = 1 := by
        rw [hξ,Measure.restrict_apply (measurableSet_singleton a),
          inter_eq_left.mpr (singleton_subset_iff.mpr ha),Measure.count_singleton]
      change G ξ a = 0
      simp only [G,he a ξ hl,ha1,if_true]
    · intro h
      apply unit_atoms_simple hl
      filter_upwards [h] with a ha
      change G ξ a = 0 at ha
      by_contra hne
      simp [G,he a ξ hl,hne] at ha
  rw [eqset]
  exact (measurable_locally_finite_locus d).inter (hF (measurableSet_singleton 0))

theorem coordinate_law_simple {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ u, ∀ K : Set (Fin d → ℝ), IsCompact K → (X u ∩ K).Finite)
    (hm : Measurable (fun u => (coordinateConfig (X u) (hx u)).val)) :
    ∀ᵐ ξ ∂P.map (fun u => (coordinateConfig (X u) (hx u)).val), IsLocallyFiniteMeasure ξ ∧
      ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S := by
  apply (ae_map_iff hm.aemeasurable (measurable_simple_locus d)).mpr
  exact ae_of_all _ fun u => ⟨(coordinateConfig (X u) (hx u)).property,_,
    locally_countable (euclidean_finite (X u) (hx u)),rfl⟩

#print axioms measurable_simple_locus
#print axioms coordinate_law_simple
end Paper2.Period
