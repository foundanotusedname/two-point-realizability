import Pilot.Paper2Full.CanonicalExclusion
import Pilot.Paper2Full.GrandMoments

/-! Both exclusions for a stationary simple process with the specified
first two factorial moments. Tests and particle counts are on the original
sample space, and the potential is only required to be even. -/
open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Paper2.Insertion Paper2.Particles
open Paper2.WindowGNZ Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem exclude_both (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : HasMoments P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hsymq : ∀ a, q (-a) = q a) (hneg : (∫⁻ u, q u) ≠ ∞) :
    (∀ z : ℝ, 0 < z → ¬ (∀ R : ℝ, 0 < R → Resamples P Z (cube d R) (volume.restrict (cube d R))
      (ENNReal.ofReal z) (field (diff p) (diff q)) (interaction (diff p) (diff q)))) ∧
    ¬ (∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M) := by
  exact ⟨fun _ hz => exclude_grand hr ha hs hc hn hk h hp hq hsym hsymq hneg hz,
    fun hu => exclude_canonical hr ha hs hc hn hk (pair_of_moments h) hp hq hsym hsymq hneg hu⟩

#print axioms exclude_both
end Paper2.Canonical
end
