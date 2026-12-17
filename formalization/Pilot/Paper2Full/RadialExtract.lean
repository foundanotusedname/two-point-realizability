import Pilot.Paper2Full.RadialObservedSlots
import Pilot.Paper2Full.RadialUniformBounds

/-! Compactness for the actual randomly centred observations. The box
index runs through the positive integers, including the first window.
The hypotheses are local moment bounds for the untranslated samples. -/
open Set MeasureTheory Metric Filter Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2400000
variable {d : ℕ}

theorem extract_observations (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (P : ℕ → Measure (Box (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (hm : ∀ n, ∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2 : ℝ≥0∞)^4 ∂P n) ≤ C) :
    ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      (∀ f : Listings d → ℝ, Continuous f → Tendsto (fun n =>
        ∫ u, f u ∂listedObservation A (ψ n + 1) (P (ψ n))) atTop (𝓝 (∫ u, f u ∂Q))) ∧
      (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L, Q (safeListings d L)ᶜ < ε ∧
        ∀ n, listedObservation A (n + 1) (P n) (safeListings d L)ᶜ < ε) ∧
      (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) ∧
      IsProbabilityMeasure (Q.map readListing) ∧
      ∀ n, (listedObservation A (n + 1) (P n)).map readListing = observedLaw A (n + 1) (P n) := by
  let R (n : ℕ) := listedObservation A (n + 1) (P n)
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun n =>
    listed_observation_probability A ha (Nat.succ_pos n) (P n)
  have h (ε : ℝ≥0∞) (he : ε ≠ 0) : ∃ L, ∀ n, R n (safeListings d L)ᶜ < ε := by
    obtain ⟨L,_,_,hL⟩ := uniform_local_bounds (d:=d) hr hc he
    exact ⟨L,fun n => lt_of_le_of_lt (listed_observation_tail A (n+1) (P n) L)
      (hL A ha _ (Nat.succ_pos n) (P n) (hm n))⟩
  obtain ⟨Q,ψ,hQ,hψ,hw,hb,hl⟩ := listed_law_limit R h
  haveI : IsProbabilityMeasure Q := hQ
  exact ⟨Q,ψ,hQ,hψ,hw,hb,hl,isProbabilityMeasure_map (readListing_measurable d).aemeasurable,
    fun n => listed_observation_eq A _ (P n)⟩

#print axioms extract_observations
end Paper2.Selection
end
