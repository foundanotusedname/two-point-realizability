import Pilot.Paper2Full.RadialShift
import Pilot.Paper2Full.PeriodStationaryRaw

/-! The weak limit of stationary laws of locally finite measures is
stationary on the full sigma algebra, with no exceptional translations. -/
open Set MeasureTheory Filter Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Period
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2300000
variable {d : ℕ}

theorem stationary_weak_limit (P : ℕ → Measure (Measure (Space d)))
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hl : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    (hp : ∀ n, ∀ w : Space d, (P n).map (fun ξ => ξ.map (fun y => w+y)) = P n)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q))) :
    ∀ w : Space d, Q.map (fun ξ => ξ.map (fun y => w+y)) = Q := by
  apply raw_translation_invariant hl
  rintro F hf hc ⟨B,hB⟩ w
  let T := fun ξ : Measure (Space d) => ξ.map (fun y => w+y)
  have ht : Measurable T := Measure.measurable_map _ (measurable_const.add measurable_id)
  have hct : Continuous (fun ξ : LocalConfig d => F (T ξ.val)) := hc.comp (translateLocal_continuous w)
  have h := hw (fun ξ => F (T ξ)) (hf.comp ht) hct ⟨B,fun ξ => hB _⟩
  have he (n : ℕ) : (∫ ξ, F (T ξ) ∂P n) = ∫ ξ, F ξ ∂P n := by
    rw [← integral_map ht.aemeasurable hf.aestronglyMeasurable,show (P n).map T = P n from hp n w]
  exact tendsto_nhds_unique (h.congr he) (hw F hf hc ⟨B,hB⟩)

#print axioms stationary_weak_limit
end Paper2.Selection
end
