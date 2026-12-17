import Pilot.Paper2Full.WindowWeight

/-! A zero exterior Boltzmann factor kills every positive-count stratum.
No distribution for the number of particles is imposed. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
variable {E : Type} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]

theorem empty_stratum {u : E → ℝ≥0∞} (hu : ∀ᵐ x ∂μ, u x = 0)
    (K : E → E → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x, weight u K x ∂tuples μ (n+1)) = 0 := by
  have hcoord : ∀ᵐ x ∂tuples μ (n+1), u (x 0) = 0 := by
    exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin (n+1) => μ) (i:=0)).eventually hu
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero
  filter_upwards [hcoord] with x hx
  unfold weight
  rw [Fin.prod_univ_succ,hx,zero_mul,zero_mul]

theorem infinite_field_zero {p q : E → E → ℝ≥0∞} {ξ : Measure E}
    (hi : ∀ᵐ x ∂μ, (∫⁻ y, p x y ∂ξ) = ∞) (n : ℕ) :
    (∫⁻ x, weight (field p q ξ) (interaction p q) x ∂tuples μ (n+1)) = 0 := by
  apply empty_stratum
  filter_upwards [hi] with x hx
  simp [field,factor,hx]

#print axioms empty_stratum
#print axioms infinite_field_zero
end Paper2.Canonical
end
