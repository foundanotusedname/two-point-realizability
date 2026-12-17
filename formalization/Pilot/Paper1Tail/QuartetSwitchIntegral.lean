import Pilot.Paper1Tail.QuartetSwitchBalance
import Pilot.Paper1Tail.QuartetSwitchOpen

/-! The change in the integral of the signed-pair contribution for the actual
random matching gives the kernel correction, on any common probability space. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d m : ℕ} {H : Type} [Fintype H] [Nonempty H] [MeasurableSpace H] [MeasurableSingletonClass H]
  {i : Fin d} {h : H → Grid d} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {view : Ω → SwitchField d H}
set_option maxHeartbeats 1900000

theorem signed_mass (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0)
    (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
    (D : Finset (Grid d)) (t : H → ℝ) {u : Grid d} (hu : u ≠ 0)
    (hp : MeasurePreserving view μ (switchLaw d H)) :
    (∫ ω, QuartetSpin.signedPair (key D i m h t) (sign D i m h t) 0 u (view ω) ∂μ) =
      - (switchLaw d H).real (rewired D i m h t 0 u) := by
  have hv : MeasurableSet (rewired D i m h t 0 u) := rewired_meas
  have he (ω : Ω) : QuartetSpin.signedPair (key D i m h t) (sign D i m h t) 0 u (view ω) =
      - (view ⁻¹' rewired D i m h t 0 u).indicator (1 : Ω → ℝ) ω := by
    rw [signed_edge hm h₀ h₁ h₂ D t hu.symm]
    by_cases hh : view ω ∈ rewired D i m h t 0 u
    · have hh' : ω ∈ view ⁻¹' rewired D i m h t 0 u := hh
      rw [Set.indicator_of_mem hh,Set.indicator_of_mem hh',Pi.one_apply]
    · have hh' : ω ∉ view ⁻¹' rewired D i m h t 0 u := hh
      rw [Set.indicator_of_not_mem hh,Set.indicator_of_not_mem hh']
  simp_rw [he]
  rw [integral_neg,integral_indicator_one (hp.measurable hv),hp.measureReal_preimage hv.nullMeasurableSet]

theorem kernel_integral (hm : ∀ j, h j ∈ box d m) (h₀ : ∀ j, h j ≠ 0)
    (h₁ : ∀ j, h j ≠ unitVec i) (h₂ : ∀ j, h j ≠ -unitVec i)
    (D : Finset (Grid d)) (t : H → ℝ) {u : Grid d} (hu : u ≠ 0)
    (hp : MeasurePreserving view μ (switchLaw d H)) (C : Grid d → ℝ) :
    kernel D i m h t C u = C u + ((law d).real (edge D 0 u) +
      ∫ ω, QuartetSpin.signedPair (key D i m h t) (sign D i m h t) 0 u (view ω) ∂μ) / 4 := by
  rw [signed_mass hm h₀ h₁ h₂ D t hu hp,kernel,sub_eq_add_neg]

#print axioms signed_mass
#print axioms kernel_integral
end Paper1Tail.QuartetSwitch
end
