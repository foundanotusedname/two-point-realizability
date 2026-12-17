import Pilot.Paper2Full.PeriodLaplaceCoordinates

/-! Measurability into configuration space from local test integrals. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
  [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem measurable_local_config (Z : Ω → LocalConfig d)
    (h : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Measurable (fun z => localIntegral (Z z) f)) : Measurable Z := by
  obtain ⟨F,e,hF,he,ht⟩ := laplace_inducing d
  have hm : Measurable (e ∘ Z) := by
    apply measurable_pi_lambda
    intro i
    apply Measurable.subtype_mk
    change Measurable (fun z => (e (Z z) i).val)
    simp only [he]
    exact (h _ (hF i).1 (hF i).2.1 (hF i).2.2).neg.exp
  apply measurable_of_isOpen
  intro U hU
  obtain ⟨V,hV,rfl⟩ := ht.isOpen_iff.mp hU
  exact hm hV.measurableSet

#print axioms measurable_local_config
end Paper2.Period
