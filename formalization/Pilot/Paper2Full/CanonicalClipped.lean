import Pilot.Paper2Full.CanonicalFubini
import Pilot.Paper2Full.RandomIntegral
import Pilot.Paper2Full.CanonicalNormalizer

/-! A positive canonical normalizer on each observed positive count forces
integrability of the clipped repulsive potential. -/
open MeasureTheory Set Filter Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p : Space d → ℝ≥0∞}

theorem clipped_integrable (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (q : Space d → ℝ≥0∞)
    {s : Set (Space d)} (hS : MeasurableSet s) (hv : volume s < ∞) (hv0 : 0 < volume s)
    (hnorm : ∀ᵐ ω ∂P, Z ω s ≠ 0 → ∃ n : ℕ, Z ω s = ↑(n+1) ∧
      0 < ∫⁻ x, weight (field (fun a y => p (a-y)) (fun a y => q (a-y)) ((Z ω).restrict sᶜ))
        (interaction (fun a y => p (a-y)) (fun a y => q (a-y))) x ∂tuples (volume.restrict s) (n+1)) :
    (∫⁻ u, min (p u) 1) ≠ ∞ := by
  intro hinf
  have he := infinite_exterior_ae hr ha hs hc hn hk h hp hinf hS hv
  have hzero : ∀ᵐ ω ∂P, Z ω s = 0 := by
    filter_upwards [he,hnorm] with ω he' hpos
    by_contra hne
    obtain ⟨n,_,hgt⟩ := hpos hne
    exact hgt.ne' (infinite_field_zero (μ:=volume.restrict s) (p:=fun a y => p (a-y))
      (q:=fun a y => q (a-y)) (ξ:=(Z ω).restrict sᶜ) he' n)
  have hm : Measurable (fun ω => Z ω s) := (Measure.measurable_coe hS).comp h.measurable
  have ht := (lintegral_eq_zero_iff hm).mpr hzero
  rw [h.first s hS] at ht
  exact (mul_ne_zero hv0.ne' (ENNReal.ofReal_pos.mpr hr).ne') ht

#print axioms clipped_integrable
end Paper2.Canonical
end
