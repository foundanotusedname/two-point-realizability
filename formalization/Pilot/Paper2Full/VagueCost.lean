import Pilot.Paper2Full.LimitGrand
import Pilot.Paper2Full.VagueLaw
import Pilot.Paper2Full.EssentialApprox

open Paper2.WindowGNZ Paper2.Particles

open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Paper2.Insertion Paper2.Particles
open scoped Topology ENNReal
noncomputable section
namespace Paper2.Limit
set_option maxHeartbeats 2500000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ}

theorem limit_approximation_cost (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    (hz : LimitMoments P Z ρ (fun x => 1+α*targetKernel k x))
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] (Q : ∀ n, Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (Q n)] (Y : ∀ n, Ξ n → Measure (Space d))
    {z : ℕ → ℝ} (p q : ℕ → Space d → ℝ≥0∞) (g : ℕ → Space d → ℝ)
    (hw : ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ u, |F u| ≤ B) →
      Tendsto (fun n => ∫ y, F (localize (Y n y)) ∂Q n) atTop
        (𝓝 (∫ y, F (localize (Z y)) ∂P)))
    (hy : ∀ n, HasMoments (Q n) (Y n) ρ (g n)) (hp' : ∀ n, Measurable (p n)) (hq' : ∀ n, Measurable (q n))
    (hsp : ∀ n x, p n (-x) = p n x) (hsq : ∀ n x, q n (-x) = q n x)
    (hneg : ∀ n, (∫⁻ u, q n u) ≠ ∞) (hzn : ∀ n, 0 < z n)
    (hu : ∀ n, ∀ R : ℝ, 0 < R → Resamples (Q n) (Y n) (cube d R) (volume.restrict (cube d R))
      (ENNReal.ofReal (z n)) (field (diff (p n)) (diff (q n))) (interaction (diff (p n)) (diff (q n))))
    (hg : Tendsto (fun n => uniformError (g n) (fun u => 1+α*targetKernel k u)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, |signedPotential (p n) (q n) u|) atTop atTop := by
  obtain ⟨δ,hd,hp,he⟩ := essential_errors hg
  exact limit_grand_divergence hr ha hs hc hn hm (tests_of_limit hz) Q Y p q g hd
    (Eventually.of_forall hp)
    (from_vague_laws hz.2.2.2.2.1 (fun n => (pair_of_moments (hy n)).locallyFinite) hw) (fun n => pair_of_moments (hy n)) hp' hq' hsp hsq hneg hzn hu he

#print axioms limit_approximation_cost
end Paper2.Limit
end
