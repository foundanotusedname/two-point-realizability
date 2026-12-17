import Pilot.Paper2Full.RadialMarkedEquality
import Pilot.Paper2Full.RadialWindowContinuous

/-! From the continuous equation to all measurable tests on the full
configuration, by comparing the two weighted laws at a fixed window. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.WindowGNZ Paper2.FiniteGNZ
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3100000
variable {d : ℕ}

theorem extend_insertion_tests (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) {s : Set (Space d)} (hs : MeasurableSet s)
    (ht : volume s ≠ ∞) {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (h : ∀ H : Measure (Space d) → ℝ≥0∞, Measurable H →
      Continuous (fun ξ : LocalConfig d => (H ξ.val).toReal) →
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ξ, H ξ ≤ C) →
      (∫⁻ ξ, ξ s * H ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂P) :
    ∀ H : Measure (Space d) → ℝ≥0∞, Measurable H →
      (∫⁻ ξ, ξ s * H ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂P := by
  have hp : Measurable (Function.uncurry (fun x y : Space d => ENNReal.ofReal (v (x-y)))) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  obtain ⟨V,hm,he⟩ := field_version hp (q:=fun _ _ => 0) measurable_const
  let L := P.withDensity (fun ξ => ξ s)
  let R := insertionLaw P s z V
  haveI : IsFiniteMeasure R := insertionLaw_finite P hl ht hz v hm he
  have hL : ∀ᵐ ξ ∂L, IsLocallyFiniteMeasure ξ := (withDensity_absolutelyContinuous P _).ae_le hl
  have hR : ∀ᵐ ξ ∂ R, IsLocallyFiniteMeasure ξ := insertionLaw_local P hl s z V
  have htest (H : Measure (Space d) → ℝ≥0∞) (hh : Measurable H) :
      (∫⁻ ξ, H ξ ∂L) = ∫⁻ ξ, ξ s * H ξ ∂P :=
    lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_coe hs) hh
  have heq : R = L := by
    apply finite_test_ext hR hL
    intro H hh hc hb
    exact (insertionLaw_test P hl s z v hm he hh).trans ((h H hh hc hb).symm.trans (htest H hh).symm)
  intro H hh
  refine (htest H hh).symm.trans ?_
  rw [← heq]
  exact insertionLaw_test P hl s z v hm he hh

#print axioms extend_insertion_tests
end Paper2.Selection
end
