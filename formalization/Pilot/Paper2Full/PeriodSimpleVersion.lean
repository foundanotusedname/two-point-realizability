import Pilot.Paper2Full.PeriodSimpleCoordinates

/-!
# Everywhere defined coordinate sets from an almost surely simple random measure

On a measurable null superset of the exceptional configurations the point
set is empty. All distributional statements use the original random law.
-/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2700000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem simple_coordinate_version {Z : Ω → Measure (Space d)} (hm : Measurable Z)
    (hl : ∀ᵐ z ∂μ, IsLocallyFiniteMeasure (Z z))
    (hs : ∀ᵐ z ∂μ, ∃ S : Set (Space d), S.Countable ∧ Z z = Measure.count.restrict S) :
    ∃ (X : Ω → Set (Fin d → ℝ))
      (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite),
      Measurable (fun z => (coordinateConfig (X z) (hx z)).val) ∧
      (fun z => (coordinateConfig (X z) (hx z)).val) =ᵐ[μ] Z ∧
      μ.map (fun z => (coordinateConfig (X z) (hx z)).val) = μ.map Z ∧
      (∀ᵐ z ∂μ, X z = coordinateAtoms (Z z)) := by
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hl.and hs))
  let Y := Nᶜ.indicator Z
  have hmY : Measurable Y := hm.indicator hNm.compl
  have hgood (z : Ω) (hz : z ∉ N) : IsLocallyFiniteMeasure (Z z) ∧
      ∃ S : Set (Space d), S.Countable ∧ Z z = Measure.count.restrict S :=
    Classical.byContradiction (fun hn => hz (hN hn))
  have he (z : Ω) (hz : z ∉ N) : Y z = Z z := indicator_of_mem (show z ∈ Nᶜ from hz) _
  have hzero (z : Ω) (hz : z ∈ N) : Y z = 0 := indicator_of_not_mem (show z ∉ Nᶜ from fun h => h hz) _
  have hly (z : Ω) : IsLocallyFiniteMeasure (Y z) := by
    by_cases hz : z ∈ N
    · rw [hzero _ hz]
      infer_instance
    · rw [he _ hz]
      exact (hgood z hz).1
  have hsy (z : Ω) : ∃ S : Set (Space d), Y z = Measure.count.restrict S := by
    by_cases hz : z ∈ N
    · exact ⟨∅,by rw [hzero _ hz,Measure.restrict_empty]⟩
    obtain ⟨S,_,hS⟩ := (hgood z hz).2
    exact ⟨S,(he _ hz).trans hS⟩
  let X (z : Ω) := coordinateAtoms (Y z)
  have hx (z : Ω) := coordinateAtoms_finite (hly z) (hsy z)
  have hae : ∀ᵐ z ∂μ, z ∉ N := by rw [ae_iff]; simpa using hN0
  have heq : (fun z => (coordinateConfig (X z) (hx z)).val) =ᵐ[μ] Z := by
    filter_upwards [hae] with z hz
    exact (coordinateAtoms_recovers (hly z) (hsy z)).trans (he z hz)
  refine ⟨X,hx,coordinateAtoms_measurable hmY hly hsy,heq,Measure.map_congr heq,?_⟩
  filter_upwards [hae] with z hz
  exact congrArg coordinateAtoms (he z hz)

#print axioms simple_coordinate_version
end Paper2.Period
