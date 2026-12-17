import Pilot.Paper2Full.RareClusterExact
import Pilot.Paper2Full.AutocorrelationInterior
import Pilot.Paper2Full.SpecificInfimum
import Pilot.Paper2Full.VagueCost
import Pilot.Paper2Full.CanonicalBoth

/-! Paper 2, exact obstruction. All conclusions use the same target, and
both exclusions quantify over arbitrary stationary candidates. Continuity
of the compactly supported kernel suffices for the assertions below. -/
open MeasureTheory ProbabilityTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare.Cox Paper2.Rare Paper2.WindowGNZ Paper2.Particles Real Paper2.Insertion Paper2.Limit Paper2.Canonical
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2
set_option maxHeartbeats 3200000

theorem exact_obstruction {d : ℕ} (hd : 0 < d) {ρ α : ℝ} (hr : 0 < ρ) (ha : 0 < α)
    {k : Space d → ℝ} (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1) (hrad : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) :
    (∀ t : Space d, 1 + (ρ:ℂ) * targetFT (fun x => (1 + α * targetKernel k x) - 1) t =
      ((1 + ρ * α * ‖targetFT k t‖^2 : ℝ) : ℂ) ∧
    1 ≤ 1 + ρ * α * ‖targetFT k t‖^2) ∧
    (∃ Y : Noise d × Noise d → Measure (Space d),
      IsPair ((law d).prod (law d)) Y ρ (fun x => 1 + α * targetKernel k x) ∧
      (∀ e : Space d ≃ᵢ Space d, ((law d).prod (law d)).map (fun p => (Y p).map e) =
        ((law d).prod (law d)).map Y) ∧
      (∀ a : ℝ, 0 < a → ¬ ∀ᵐ p ∂(law d).prod (law d), ∀ y w : Space d,
        0 < Y p {y} → 0 < Y p {w} → y ≠ w → a ≤ dist y w) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ (ι : Type) (D : ι → Set (Space d)), (∀ i, MeasurableSet (D i)) →
        Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, 2*r < dist x y) →
        iIndepFun (fun i p => (Y p).restrict (D i)) ((law d).prod (law d))) ∧
      ∀ (ι : Type) [Fintype ι] (v : ℕ → ι → Space d),
        Pairwise (fun i j => Tendsto (fun n => dist (v n i) (v n j)) atTop atTop) →
        ∀ A : ι → Set (Measure (Space d)), (∀ i, MeasurableSet (A i)) →
        Tendsto (fun n => ((law d).prod (law d)).real (⋂ i, (shiftMeasure (v n i) ∘ Y) ⁻¹' A i))
          atTop (𝓝 (∏ i, (((law d).prod (law d)).map Y).real (A i)))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Z : Ω → Measure (Space d)} {p q : Space d → ℝ≥0∞}
      (_h : HasMoments P Z ρ (fun u => 1+α*targetKernel k u))
    (_hp : Measurable p) (_hq : Measurable q) (_hsym : ∀ a, p (-a) = p a)
    (_hsymq : ∀ a, q (-a) = q a) (_hneg : (∫⁻ u, q u) ≠ ∞),
    (∀ z : ℝ, 0 < z → ¬ (∀ R : ℝ, 0 < R → Resamples P Z (cube d R) (volume.restrict (cube d R))
      (ENNReal.ofReal z) (field (diff p) (diff q)) (interaction (diff p) (diff q)))) ∧
    ¬ (∀ R : ℝ, 0 < R → ∃ M, Specification P Z p q (cube d R) M)) ∧
    (∀ (_hsmall : α < min (1/(4 * supNorm (targetKernel k))) (1/(2 * Real.exp 1 * ρ))),
    ∃ p ∈ interior (feasible d ρ), ⇑p.val.fst =ᵐ[volume] (fun x => α * targetKernel k x)) ∧
    (let S := entropyValues ρ (fun x => 1+α*targetKernel k x)
     IsGLB S 0 ∧ 0 ∉ S ∧ ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, s < ENNReal.ofReal ε) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Z : Ω → Measure (Space d)}
      (_hz : LimitMoments P Z ρ (fun x => 1+α*targetKernel k x))
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] (Q : ∀ n, Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (Q n)] (Y : ∀ n, Ξ n → Measure (Space d))
    {z : ℕ → ℝ} (p q : ℕ → Space d → ℝ≥0∞) (g : ℕ → Space d → ℝ)
    (_hw : ∀ F : LocalConfig d → ℝ, Continuous F → (∃ B, ∀ u, |F u| ≤ B) →
      Tendsto (fun n => ∫ y, F (localize (Y n y)) ∂Q n) atTop
        (𝓝 (∫ y, F (localize (Z y)) ∂P)))
    (_hy : ∀ n, HasMoments (Q n) (Y n) ρ (g n)) (_hp' : ∀ n, Measurable (p n)) (_hq' : ∀ n, Measurable (q n))
    (_hsp : ∀ n x, p n (-x) = p n x) (_hsq : ∀ n x, q n (-x) = q n x)
    (_hneg : ∀ n, (∫⁻ u, q n u) ≠ ∞) (_hzn : ∀ n, 0 < z n)
    (_hu : ∀ n, ∀ R : ℝ, 0 < R → Resamples (Q n) (Y n) (cube d R) (volume.restrict (cube d R))
      (ENNReal.ofReal (z n)) (field (diff (p n)) (diff (q n))) (interaction (diff (p n)) (diff (q n))))
    (_hg : Tendsto (fun n => uniformError (g n) (fun u => 1+α*targetKernel k u)) atTop (𝓝 0)),
    Tendsto (fun n => ∫ u, |signedPotential (p n) (q n) u|) atTop atTop) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  refine ⟨Paper2.PairProcess.target_spectrum (hs.integrable_of_hasCompactSupport hc) hr ha,
    Paper2.Rare.Cox.exact_realization hd hs hc hn hm hr ha hrad, ?_,
    Paper2.PairProcess.autocorrelation_interior hd hr ha hs hc hn hm,
    Paper2.Rare.specific_infimum hd hr ha hs hc hn hm, ?_⟩
  · intro Ω _ P _ Z p q h hp hq hsym hsymq hneg
    exact Paper2.Canonical.exclude_both hr ha hs hc hn hm h hp hq hsym hsymq hneg
  · intro Ω _ P _ Z hz Ξ _ Q _ Y z p q g hw hy hp hq hsp hsq hneg hzn hu hg
    exact Paper2.Limit.limit_approximation_cost hr ha hs hc hn hm hz Q Y p q g hw hy hp hq hsp hsq hneg hzn hu hg

#print axioms exact_obstruction
end Paper2
end
