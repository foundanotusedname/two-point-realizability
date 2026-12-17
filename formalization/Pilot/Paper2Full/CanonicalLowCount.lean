import Pilot.Paper2Full.CanonicalEighth
import Pilot.Paper2Full.CanonicalCountBound
import Pilot.Paper2Full.CanonicalSpecification

/-! Control of the low-count event for the count retained by the update. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ}
  {s : Set (Space d)} {N : Ω → ℕ}

theorem low_count_eighth (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hm : MeasurableSet s) (hv : 0 < volume s) (ht : volume s ≠ ∞)
    (hV : (ρ+ρ^2*α)/(volume s).toReal ≤ (ρ/2)^2/8)
    (he : ∀ᵐ ω ∂P, Z ω s = ↑(N ω)) :
    P {ω | (N ω : ℝ) < (ρ/2)*(volume s).toReal} ≤ ENNReal.ofReal (1/8) := by
  obtain ⟨hi,hu⟩ := normalized_count ha hs hc hn hk h hm hv ht
  let X := fun ω => ((Z ω s).toReal / (volume s).toReal - ρ)^2
  have hX : Measurable X := by
    have hm' := (Measure.measurable_coe hm).comp h.measurable
    exact ((hm'.ennreal_toReal.div_const _).sub measurable_const).pow_const _
  apply eighth_bound hX.ennreal_ofReal.aemeasurable (by positivity : 0 < (ρ/2)^2)
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hu.trans hV)
  filter_upwards [he] with ω hω
  intro hw
  change (N ω : ℝ) < (ρ/2)*(volume s).toReal at hw
  have hlt := (div_lt_iff₀ (ENNReal.toReal_pos hv.ne' ht)).mpr hw
  apply ENNReal.ofReal_le_ofReal
  unfold X
  rw [hω,ENNReal.toReal_natCast]
  have hx : ρ/2 ≤ ρ - (N ω : ℝ)/(volume s).toReal := by linarith
  rw [← neg_sq ((N ω : ℝ)/(volume s).toReal - ρ),neg_sub]
  exact pow_le_pow_left₀ (by positivity) hx 2

#print axioms low_count_eighth
end Paper2.Canonical
end
