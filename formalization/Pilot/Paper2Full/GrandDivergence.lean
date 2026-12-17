import Pilot.Paper2Full.GibbsTests
import Pilot.Paper2Full.VagueTests
import Pilot.Paper2Full.FromGNZ

/-! Approximation cost for a sequence of grand canonical box specifications.
The nonnegative functions p and q represent the two parts of the potential.
Only the attractive part is assumed integrable. -/
open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Paper2.Insertion
open scoped Topology ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 2500000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ}

theorem grand_divergence (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    (hz : IsPair P Z ρ (fun x => 1+α*targetKernel k x))
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] (Q : ∀ n, Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (Q n)] (Y : ∀ n, Ξ n → Measure (Space d))
    {δ z : ℕ → ℝ} (p q : ℕ → Space d → ℝ≥0∞) (g : ℕ → Space d → ℝ)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 ≤ δ n)
    (hw : ∀ F : (PositiveTest d → ℝ) → ℝ, Continuous F → (∃ B, ∀ u, |F u| ≤ B) →
      Tendsto (fun n => ∫ y, F (coordinates (Y n y)) ∂Q n) atTop
        (𝓝 (∫ y, F (coordinates (Z y)) ∂P)))
    (hy : ∀ n, IsPair (Q n) (Y n) ρ (g n)) (hp' : ∀ n, Measurable (p n)) (hq' : ∀ n, Measurable (q n))
    (hsp : ∀ n x, p n (-x) = p n x) (hsq : ∀ n x, q n (-x) = q n x)
    (hneg : ∀ n, (∫⁻ u, q n u) ≠ ∞) (hzn : ∀ n, 0 < z n)
    (hu : ∀ n, ∀ R : ℝ, 0 < R → Resamples (Q n) (Y n) (cube d R) (volume.restrict (cube d R))
      (ENNReal.ofReal (z n)) (field (diff (p n)) (diff (q n))) (interaction (diff (p n)) (diff (q n))))
    (hg : ∀ᶠ n in atTop, ∀ᵐ u ∂volume, |g n u - (1+α*targetKernel k u)| ≤ δ n) :
    Tendsto (fun n => ∫ u, |signedPotential (p n) (q n) u|) atTop atTop := by
  choose L hl hel using fun n => measurable_rate (hy n) (hp' n) (hq' n) (z n)
  have hδ : ∀ᶠ n in atTop, δ n < 1/2 := hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have ht := (hδ.and hg).mono fun n h => gibbs_tests (hy n) hr (hzn n) (hp' n) (hq' n)
    (hsp n) (hsq n) (hu n) (hneg n) ha hs hc hn hm h.1.le h.2 (hel n)
  refine divergence_from_gnz hr ha hs hc hm hz Q Y (z:=z) (fun n => signedPotential (p n) (q n)) g L
    (fun n a y => localEnergy (p n) (q n) a (Y n y)) hd hp (vague_tests Q Y hw) ?_ ?_ ?_
  · filter_upwards [ht,hg] with n h hgn
    exact ⟨(hy n).measurable,hl n,hzn n,h.1,h.2.1,h.2.2.1,h.2.2.2.1,hgn⟩
  · exact ht.mono fun _ h => h.2.2.2.2.1
  · exact ht.mono fun _ h => h.2.2.2.2.2

#print axioms grand_divergence
end Paper2.WindowGNZ
end
