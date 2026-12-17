import Pilot.Paper2Full.CanonicalNegative
import Pilot.Paper2Full.CanonicalNonnegative

/-! Exclusion of every canonical candidate with the target density. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ Paper2.Rare Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2300000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem exclude_canonical (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M) :
    False := by
  have hpos := (canonical_integrable hr ha hs hc hn hk h hp hq hsym hsymq hneg hu).1
  have hlt := canonical_strict_negative hr ha hs hc hn hk h hp hq hsym hsymq hneg hu
  exact (not_lt_of_ge (canonical_nonnegative hr ha hs hc hn hk h hp hq hsym hsymq hpos hneg hu)) hlt

#print axioms exclude_canonical
end Paper2.Canonical
end
