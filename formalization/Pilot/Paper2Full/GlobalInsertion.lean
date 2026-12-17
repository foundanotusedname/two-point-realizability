import Pilot.Paper2Full.MeasurableRate
import Pilot.Paper2Full.CubeExhaustion

/-! Real insertion moments on the entire space, deduced from box updates. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 2000000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {z : ℝ} {p q : Space d → ℝ≥0∞} {ρ : ℝ} {g : Space d → ℝ}

theorem global_insertion (h : IsPair P Z ρ g) (hr : 0 < ρ) (hz : 0 < z)
    (hp : Measurable p) (hq : Measurable q) (hsp : ∀ x, p (-x) = p x) (hsq : ∀ x, q (-x) = q x)
    (hd : ∀ R : ℝ, 0 < R → Resamples P Z (cube d R) (volume.restrict (cube d R)) (ENNReal.ofReal z)
      (field (diff p) (diff q)) (interaction (diff p) (diff q)))
    (hneg : (∫⁻ u, q u) ≠ ∞) {c C : ℝ≥0∞} (hc : c ≠ 0) (hC : C ≠ ∞)
    (hg : ∀ᵐ u ∂volume, c ≤ ENNReal.ofReal (ρ^2 * g u) ∧ ENNReal.ofReal (ρ^2 * g u) ≤ C)
    {L : Space d → Ω → ℝ} (he : ∀ a, L a =ᵐ[P] fun ω => (rate p q z a (Z ω)).toReal) :
    (∫⁻ u, p u) ≠ ∞ ∧ Integrable (signedPotential p q) ∧
    Integrable (fun u => signedPotential p q u * g u) ∧
    ∀ᵐ a ∂volume,
      let H := fun ω => localEnergy p q a (Z ω)
      (∀ᵐ ω ∂P, L a ω = z * exp (-H ω)) ∧ Integrable (L a) P ∧ Integrable H P ∧
      Integrable (fun ω => L a ω * H ω) P ∧ (∫ ω, L a ω ∂P) = ρ ∧
      (∫ ω, H ω ∂P) = ρ * (∫ u, signedPotential p q u) ∧
      (∫ ω, L a ω * H ω ∂P) = ρ^2 * (∫ u, signedPotential p q u * g u) := by
  haveI : NeZero (volume.restrict (cube d 1)) := cube_nonzero zero_lt_one
  obtain ⟨hpg,hpos⟩ := finite_positive_part h (cube_open 1).measurableSet ENNReal.ofReal_ne_top
    hp hq hsp hsq (hd 1 zero_lt_one) hneg hc hC hg
  have hqg : (∫⁻ u, q u * ENNReal.ofReal (ρ^2*g u)) ≠ ∞ := by
    have ht : (∫⁻ u, q u * C) ≠ ∞ := by
      rw [lintegral_mul_const _ hq]
      exact ENNReal.mul_ne_top hneg hC
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) ht.lt_top)
    filter_upwards [hg] with u hu using mul_le_mul_left' hu.2 (q u)
  obtain ⟨hv,ev⟩ := spatial_mean hp hq hpos hneg
  obtain ⟨hvg,evg⟩ := weighted_spatial_mean hp hq h.corr_measurable h.corr_nonneg hr hpg hqg
  refine ⟨hpos,hv,hvg,cube_ae ?_⟩
  intro R hR
  haveI : NeZero (volume.restrict (cube d R)) := cube_nonzero hR
  have hl := local_insertion h (cube_open R).measurableSet hz hp hq hsp hsq (hd R hR) hneg hc hC hg
  filter_upwards [hl] with a ha
  obtain ⟨ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩ := ha
  have hh := (he a).mul (Filter.EventuallyEq.refl (ae P) (fun ω => localEnergy p q a (Z ω)))
  refine ⟨(he a).trans ha1,ha2.congr (he a).symm,ha3,ha4.congr hh.symm,
    (integral_congr_ae (he a)).trans ha5,?_,?_⟩
  · rw [ev]
    exact ha6
  · rw [evg]
    exact (integral_congr_ae hh).trans ha7

#print axioms global_insertion
end Paper2.WindowGNZ
end
