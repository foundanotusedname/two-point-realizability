import Pilot.Paper2Full.PeriodPushStationary

/-! Ergodicity on the evaluation sigma algebra of the actual counting law. -/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem coordinate_law_ergodic (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hm : Measurable (fun z => (coordinateConfig (X z) (hx z)).val))
    (U : (Fin d → ℝ) → Ω → Ω)
    (ht : ∀ v z y, y ∈ X (U v z) ↔ v + y ∈ X z)
    (he : ∀ A : Set Ω, MeasurableSet A → (∀ x, U x ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ Aᶜ = 0) :
    let Q := μ.map (fun z => (coordinateConfig (X z) (hx z)).val)
    ∀ C : Set (Measure (Space d)), MeasurableSet C →
      (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' C =ᵐ[Q] C) →
      Q C = 0 ∨ Q Cᶜ = 0 := by
  intro Q C hc hi
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let Z (z : Ω) := (coordinateConfig (X z) (hx z)).val
  have hA : MeasurableSet (Z ⁻¹' C) := hm hc
  have hu (x : Fin d → ℝ) : U x ⁻¹' (Z ⁻¹' C) =ᵐ[μ] Z ⁻¹' C := by
    let w := e.symm (-x)
    have hw : -(e w) = x := by simp [w]
    let R (ξ : Measure (Space d)) := ξ.map (fun y => w+y)
    have hcomm : R ∘ Z = Z ∘ U x := by
      funext z
      have ht' := translated_coordinate_count X hx U ht w z
      change R (Z z) = Z (U (-(e w)) z) at ht'
      rw [hw] at ht'
      exact ht'
    have hmap : ∀ᵐ z ∂μ, ((R ⁻¹' C) (Z z)) = C (Z z) :=
      ae_of_ae_map hm.aemeasurable (hi w)
    filter_upwards [hmap] with z hz
    change C (Z (U x z)) = C (Z z)
    change C (R (Z z)) = C (Z z) at hz
    exact (congrArg C (congrFun hcomm z)).symm.trans hz
  have h := he _ hA hu
  change μ.map Z C = 0 ∨ μ.map Z Cᶜ = 0
  rw [Measure.map_apply hm hc,Measure.map_apply hm hc.compl,preimage_compl]
  exact h

#print axioms coordinate_law_ergodic
end Paper2.Period
