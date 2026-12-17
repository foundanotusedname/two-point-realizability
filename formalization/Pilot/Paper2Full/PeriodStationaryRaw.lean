import Pilot.Paper2Full.PeriodTranslationLocal
import Pilot.Paper2Full.PeriodBorelCount
import Pilot.Paper2Full.PeriodInvariantLaw

/-!
# Translation invariance on the sigma algebra of raw counting measures

The law comparison first takes place in the vague topology. A Borel map
back to the raw measure recovers the full equality of counting laws.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2900000
variable {d : ℕ}

theorem raw_translation_invariant {P : Measure (Measure (Space d))} [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (h : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      ∀ w : Space d, (∫ ξ, F (ξ.map (fun z => w+z)) ∂P) = ∫ ξ, F ξ ∂P) (w : Space d) :
    P.map (fun ξ => ξ.map (fun z => w+z)) = P := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  let R (ξ : Measure (Space d)) := ξ.map (fun z => w+z)
  have hm : Measurable R := Measure.measurable_map _ (measurable_const.add measurable_id)
  have ht : P.map (localize ∘ R) = P.map localize := translated_configuration_law h w
  have hv : Measurable (fun ξ : LocalConfig d => ξ.val) := measurable_config_val
  have he := congrArg (fun Q : Measure (LocalConfig d) => Q.map (fun ξ => ξ.val)) ht
  change (P.map (localize ∘ R)).map (fun ξ => ξ.val) = (P.map localize).map (fun ξ => ξ.val) at he
  rw [Measure.map_map hv (measurable_localize.comp hm),Measure.map_map hv measurable_localize] at he
  calc
    P.map R = P.map ((fun ξ : LocalConfig d => ξ.val) ∘ (localize ∘ R)) := by
      apply Measure.map_congr
      filter_upwards [hl] with ξ hξ
      exact (localize_val (translated_locally_finite hξ w)).symm
    _ = P.map ((fun ξ : LocalConfig d => ξ.val) ∘ localize) := he
    _ = P.map id := by
      apply Measure.map_congr
      filter_upwards [hl] with ξ hξ
      exact localize_val hξ
    _ = P := Measure.map_id

#print axioms raw_translation_invariant
end Paper2.Period
