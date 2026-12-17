import Pilot.Paper2Full.CanonicalStrictSign
import Pilot.Paper2Full.CanonicalFiniteReference
import Pilot.Paper2Full.RealPotential

/-! The canonical sign obstruction with no auxiliary assumptions on the reference measure. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Paper2.Rare Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2300000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem canonical_strict_negative (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M) :
    (∫ x, signedPotential p q x * targetKernel k x) < 0 := by
  obtain ⟨σ,V,hσ,hv,ev,_,hi⟩ := finite_reference hr ha.le hs hc hn hk h hp hq hsym hsymq hneg hu
  haveI : IsFiniteMeasure σ := hσ
  have hpos := (canonical_integrable hr ha hs hc hn hk h hp hq hsym hsymq hneg hu).1
  exact strict_shift_sign h hv hi ev hr ha hs hc hn hk hp hq hpos hneg

#print axioms canonical_strict_negative
end Paper2.Canonical
end
