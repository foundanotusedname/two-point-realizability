import Pilot.Paper2Full.GlobalInsertion
import Pilot.Paper2Full.DensityControl
import Pilot.Paper2Full.JensenResample

/-! Insertion and exponential tests under the original Gibbs weights. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 2300000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {z α δ : ℝ} {p q : Space d → ℝ≥0∞} {ρ : ℝ} {g k : Space d → ℝ}

theorem gibbs_tests (h : IsPair P Z ρ g) (hr : 0 < ρ) (hz : 0 < z)
    (hp : Measurable p) (hq : Measurable q) (hsp : ∀ x, p (-x) = p x) (hsq : ∀ x, q (-x) = q x)
    (hd : ∀ R : ℝ, 0 < R → Resamples P Z (cube d R) (volume.restrict (cube d R)) (ENNReal.ofReal z)
      (field (diff p) (diff q)) (interaction (diff p) (diff q)))
    (hneg : (∫⁻ u, q u) ≠ ∞) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hk : (∫ x, k x) = 1) (hδ : δ ≤ 1/2)
    (hg : ∀ᵐ u ∂volume, |g u - (1+α*targetKernel k u)| ≤ δ)
    {L : Space d → Ω → ℝ} (he : ∀ a, L a =ᵐ[P] fun ω => (rate p q z a (Z ω)).toReal) :
    Integrable (signedPotential p q) ∧ Integrable (fun u => signedPotential p q u * g u) ∧
    Integrable (fun u => signedPotential p q u * targetKernel k u) ∧
    (0 ≤ ∫ u, signedPotential p q u * targetKernel k u) ∧
    (∀ᵐ a ∂volume,
      let H := fun ω => localEnergy p q a (Z ω)
      (∀ᵐ ω ∂P, L a ω = z * exp (-H ω)) ∧ Integrable (L a) P ∧ Integrable H P ∧
      Integrable (fun ω => L a ω * H ω) P ∧ (∫ ω, L a ω ∂P) = ρ ∧
      (∫ ω, H ω ∂P) = ρ * (∫ u, signedPotential p q u) ∧
      (∫ ω, L a ω * H ω ∂P) = ρ^2 * (∫ u, signedPotential p q u * g u)) ∧
    ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) → ∀ t : ℝ, 0 < t →
      (∫ ω, shot Z f ω * exp (-(t*shot Z f ω)) ∂P) =
        ∫ a, f a * exp (-(t*f a)) * (∫ ω, exp (-(t*shot Z f ω)) * L a ω ∂P) := by
  obtain ⟨c,C,hc0,hC,hb⟩ := near_target_bounds hr ha hs hc hn hδ hg
  obtain ⟨hi,hv,hvg,hl⟩ := global_insertion h hr hz hp hq hsp hsq hd hneg hc0 hC hb he
  refine ⟨hv,hvg,kernel_integrable_mul hv hs hc,?_,hl,?_⟩
  · obtain ⟨R,hR,hsub⟩ := cube_support hc
    exact resample_energy_nonneg hs hc hn hk (cube_open R).measurableSet (cube_volume hR).2 hsub
      hp hq hsp hsq hi hneg h.measurable h.locallyFinite h.first (ENNReal.ofReal_pos.mpr hz).ne'
      ENNReal.ofReal_ne_top (hd R hR)
  · intro f hf hcf hnf t ht
    obtain ⟨R,hR,hsub⟩ := cube_support hcf
    refine rate_tilt_global h (cube_open R).measurableSet hp hq hsp hsq (hd R hR) he hf hcf hnf ?_ ht
    intro a ha'
    by_contra hne
    exact ha' (hsub (show a ∈ Function.support f from hne))

#print axioms gibbs_tests
end Paper2.WindowGNZ
end
