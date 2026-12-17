import Pilot.Paper2Full.VagueLaw

/-! Local test integrals require only the defining configuration topology. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period
variable {d : ℕ}

def localIntegral (ξ : LocalConfig d) (f : Space d → ℝ) := ∫ a, f a ∂ξ.val

theorem local_test_integrable (ξ : LocalConfig d) {f : Space d → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) : Integrable f ξ.val := by
  letI : IsLocallyFiniteMeasure ξ.val := ξ.property
  exact hc.integrable_of_hasCompactSupport hs

theorem local_integral_continuous {f : Space d → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun ξ : LocalConfig d => localIntegral ξ f) := by
  have he : Continuous (signedCoordinates (d := d)) := continuous_induced_dom
  exact (continuous_apply (⟨f,hf,hs⟩ : SignedTest d)).comp he

#print axioms localIntegral
#print axioms local_test_integrable
#print axioms local_integral_continuous
end Paper2.Period
