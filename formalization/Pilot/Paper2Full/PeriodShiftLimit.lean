import Pilot.Paper2Full.PeriodStationaryRaw
import Pilot.Paper2Full.PeriodPushStationary

/-!
# Invariance of fixed-template weak limits

A translation of the counting measure is a translation by the opposite
vector on the sample space. Continuity of the action on local configurations
passes invariance to the weak limit on the full counting sigma algebra.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3200000
variable {d : ℕ}

theorem weak_law_translation (P : ℕ → Measure (Measure (Space d)))
    (Q : Measure (Measure (Space d))) [IsProbabilityMeasure Q]
    (hl : ∀ᵐ ξ ∂Q, IsLocallyFiniteMeasure ξ)
    (hp : ∀ n, ∀ w : Space d, (P n).map (fun ξ => ξ.map (fun y => w+y)) = P n)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ c, ∀ ξ, |F ξ| ≤ c) →
      Tendsto (fun n => ∫ ξ, F ξ ∂P n) atTop (𝓝 (∫ ξ, F ξ ∂Q))) (w : Space d) :
    Q.map (fun ξ => ξ.map (fun y => w+y)) = Q := by
  refine raw_translation_invariant hl ?_ w
  rintro F hm hc ⟨c,hb⟩ v
  let S := fun ξ : Measure (Space d) => ξ.map (fun y => v+y)
  have hs : Measurable S := Measure.measurable_map _ (measurable_const.add measurable_id)
  let T (ξ : LocalConfig d) : LocalConfig d := ⟨S ξ.val,translated_locally_finite ξ.property v⟩
  have ht : Continuous (fun ξ : LocalConfig d => F (S ξ.val)) := by
    refine hc.comp (show Continuous T from ?_)
    have hind : Topology.IsInducing (signedCoordinates (d:=d)) := ⟨rfl⟩
    apply hind.continuous_iff.mpr
    apply continuous_pi
    intro f
    let e : Space d ≃ₜ Space d := Homeomorph.addLeft v
    let g : SignedTest d := ⟨f.val ∘ e,f.property.1.comp e.continuous,
      f.property.2.comp_homeomorph e⟩
    have heq : (fun ξ : LocalConfig d => signedCoordinates (T ξ) f) =
        fun ξ => signedCoordinates ξ g := funext fun _ =>
      integral_map e.continuous.measurable.aemeasurable f.property.1.aestronglyMeasurable
    change Continuous (fun ξ : LocalConfig d => signedCoordinates (T ξ) f)
    rw [heq]
    exact (continuous_apply g).comp hind.continuous
  have hlim := hw (fun ξ => F (S ξ)) (hm.comp hs) ht ⟨c,fun _ => hb _⟩
  have he (n : ℕ) : (∫ ξ, F (S ξ) ∂P n) = ∫ ξ, F ξ ∂P n := by
    rw [← integral_map hs.aemeasurable hm.aestronglyMeasurable]
    exact congrArg (fun R : Measure (Measure (Space d)) => ∫ ξ, F ξ ∂ R) (hp n v)
  simp only [he] at hlim
  exact tendsto_nhds_unique hlim (hw F hm hc ⟨c,hb⟩)

#print axioms weak_law_translation
end Paper2.Period
