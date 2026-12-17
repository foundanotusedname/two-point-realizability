import Pilot.Paper2Full.BatchDistinct
import Pilot.Paper2Full.GibbsEnergy
import Pilot.Paper2Full.CanonicalNegativeCost

/-! Removal of the collision set for an unnormalised diffuse window law. -/
open MeasureTheory Set Real Paper2.FiniteGNZ Paper2.WindowGNZ Paper2.Insertion
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
variable {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem diffuse_tuples (μ : Measure E) [IsFiniteMeasure μ] [NoAtoms μ] (hμ : 0 < μ univ) (n : ℕ) :
    ∀ᵐ x ∂tuples μ n, Function.Injective x := by
  let ν := (μ univ)⁻¹ • μ
  have ht := (measure_lt_top μ univ).ne
  haveI : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hμ.ne' ht]
  haveI : NoAtoms ν := by
    constructor
    intro x
    simp [ν]
  have hd : μ ≤ μ univ • ν := by
    unfold ν
    rw [smul_smul,ENNReal.mul_inv_cancel hμ.ne' ht,one_smul]
  have he := particles_domination ν μ (μ univ) ht hd n
  have hv : ∀ᵐ x ∂((μ univ)^n • particles ν n), Function.Injective x :=
    Measure.ae_smul_measure (Paper2.Rare.distinct_locations ν n) ((μ univ)^n)
  exact ae_mono he hv

theorem diffuse_bound (μ : Measure E) [IsFiniteMeasure μ] [NoAtoms μ] (hμ : 0 < μ univ)
    (p q : E → E → ℝ≥0∞) (η : Measure E) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ x ∂tuples μ n, negativeCost q η (fill 0 x) ≤ ENNReal.ofReal T →
      weight (field p q η) (interaction p q) x ≤ ENNReal.ofReal (exp T) := by
  filter_upwards [diffuse_tuples μ hμ n] with x hx
  exact fun he => weight_cost_bound p q η x hx he hT

#print axioms diffuse_tuples
#print axioms diffuse_bound
end Paper2.Canonical
end
