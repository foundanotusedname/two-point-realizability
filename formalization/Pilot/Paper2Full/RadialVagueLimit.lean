import Pilot.Paper2Full.RadialExtract
import Pilot.Paper2Full.RadialVague
import Pilot.Paper2Full.RadialConverge

/-! Passage from compact listings to the original observed counting measures
for all bounded measurable observables continuous in the vague topology. -/
open Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d : ℕ}

theorem observed_vague_limit (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (P : ℕ → Measure (Box (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (hm : ∀ n, ∀ a : Space d, (∫⁻ x, (localN (ball a r) x.2 : ℝ≥0∞)^4 ∂P n) ≤ C) :
    ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      (∀ f : Listings d → ℝ, Continuous f → Tendsto (fun n =>
        ∫ u, f u ∂listedObservation A (ψ n + 1) (P (ψ n))) atTop (𝓝 (∫ u, f u ∂Q))) ∧
      (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) ∧
      IsProbabilityMeasure (Q.map readListing) ∧
      ∀ F : Measure (Space d) → ℝ, Measurable F →
        Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
        Tendsto (fun n => ∫ ξ, F ξ ∂observedLaw A (ψ n+1) (P (ψ n))) atTop
          (𝓝 (∫ ξ, F ξ ∂Q.map readListing)) := by
  obtain ⟨Q,ψ,hQ,hψ,hw,hb,hl,hp,hmap⟩ := extract_observations A ha P hr hc hm
  refine ⟨Q,ψ,hQ,hψ,hw,hl,hp,?_⟩
  rintro F hf hcont ⟨B,hB⟩
  let R (n : ℕ) := listedObservation A (ψ n+1) (P (ψ n))
  haveI : IsProbabilityMeasure Q := hQ
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun n =>
    listed_observation_probability A ha (Nat.succ_pos _) _
  have hs (δ : ℝ≥0∞) (hd : δ ≠ 0) : ∃ K : Set (Listings d), IsClosed K ∧
      Continuous (fun u : K => F (readListing u.val)) ∧ Q Kᶜ < δ ∧ ∀ n, R n Kᶜ < δ := by
    obtain ⟨L,hq,hn⟩ := hb δ hd
    refine ⟨safeListings d L,safe_closed d L,?_,hq,fun n => hn (ψ n)⟩
    have ht := hcont.comp (continuous_read_safe d L)
    have he : (fun u : safeListings d L => F (readListing u.val)) =
        (fun ξ : LocalConfig d => F ξ.val) ∘ (fun u : safeListings d L => localize (readListing u.val)) := by
      funext u
      simp only [Function.comp_apply,localize_val (read_locally_finite u.property)]
    rw [he]
    exact ht
  have ht := convergence_on_closed_sets R Q hw (F:=fun u => F (readListing u))
    (hf.comp (readListing_measurable d)) (fun u => hB (readListing u)) hs
  rw [integral_map (readListing_measurable d).aemeasurable hf.aestronglyMeasurable]
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  change (∫ u, F (readListing u) ∂listedObservation A (ψ n+1) (P (ψ n))) =
    ∫ ξ, F ξ ∂observedLaw A (ψ n+1) (P (ψ n))
  rw [← hmap (ψ n)]
  exact (integral_map (readListing_measurable d).aemeasurable hf.aestronglyMeasurable).symm

#print axioms observed_vague_limit
end Paper2.Selection
end
