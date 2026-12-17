import Pilot.Paper2Full.LocalInsertion

/-! Passing from separate nonnegative energies to the signed spatial
integrals in the covariance formula. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1100000
variable {d : ℕ} {p q : Space d → ℝ≥0∞} {ρ : ℝ} {g : Space d → ℝ}

def signedPotential (p q : Space d → ℝ≥0∞) (u : Space d) := (p u).toReal - (q u).toReal

theorem spatial_mean (hp : Measurable p) (hq : Measurable q)
    (hi : (∫⁻ u, p u) ≠ ∞) (hj : (∫⁻ u, q u) ≠ ∞) :
    Integrable (signedPotential p q) ∧
    (∫ u, signedPotential p q u) = (∫⁻ u, p u).toReal - (∫⁻ u, q u).toReal := by
  have h1 := integrable_toReal_of_lintegral_ne_top hp.aemeasurable hi
  have h2 := integrable_toReal_of_lintegral_ne_top hq.aemeasurable hj
  refine ⟨h1.sub h2,?_⟩
  unfold signedPotential
  rw [integral_sub h1 h2,integral_toReal hp.aemeasurable (ae_lt_top' hp.aemeasurable hi),
    integral_toReal hq.aemeasurable (ae_lt_top' hq.aemeasurable hj)]

theorem weighted_spatial_mean (hp : Measurable p) (hq : Measurable q)
    (hg : Measurable g) (hn : ∀ u, 0 ≤ g u) (hr : 0 < ρ)
    (hi : (∫⁻ u, p u * ENNReal.ofReal (ρ^2*g u)) ≠ ∞)
    (hj : (∫⁻ u, q u * ENNReal.ofReal (ρ^2*g u)) ≠ ∞) :
    Integrable (fun u => signedPotential p q u * g u) ∧
    ρ^2 * (∫ u, signedPotential p q u * g u) =
      (∫⁻ u, p u * ENNReal.ofReal (ρ^2*g u)).toReal -
        (∫⁻ u, q u * ENNReal.ofReal (ρ^2*g u)).toReal := by
  let D := fun u => ENNReal.ofReal (ρ^2*g u)
  have hm : Measurable D := (measurable_const.mul hg).ennreal_ofReal
  have he : signedPotential (fun u => p u * D u) (fun u => q u * D u) =
      fun u => ρ^2 * (signedPotential p q u * g u) := by
    funext u
    simp only [signedPotential,D,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg ρ) (hn u))]
    ring
  obtain ⟨h1,h2⟩ := spatial_mean (hp.mul hm) (hq.mul hm) hi hj
  change Integrable (signedPotential (fun u => p u * D u) (fun u => q u * D u)) at h1
  rw [he] at h1
  have h3 := h1.const_mul ((ρ^2)⁻¹)
  have h4 : Integrable (fun u => signedPotential p q u * g u) := by
    simpa only [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'),one_mul] using h3
  refine ⟨h4,?_⟩
  rw [← integral_const_mul,← he]
  exact h2

#print axioms spatial_mean
#print axioms weighted_spatial_mean
end Paper2.WindowGNZ
end
