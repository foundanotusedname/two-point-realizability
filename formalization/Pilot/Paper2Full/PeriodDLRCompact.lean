import Pilot.Paper2Full.PeriodRadialTuple
import Pilot.Paper2Full.PeriodListingLimit

/-!
# Subsequence compactness of infinite-volume DLR point fields

An expanding ball is lifted through the resampling equations at each index.
The tuple distribution is used only for compactness. The limit holds on the
original untruncated laws of counting measures, on one subsequence for all tests.
-/
open Set Metric Filter Topology MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ
  Paper2.Selection Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem dlr_compact_subsequence (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ℕ → Ω → Measure (Space d)) (hm : ∀ n, Measurable (Z n))
    (hl : ∀ n, ∀ᵐ sample ∂P n, IsLocallyFiniteMeasure (Z n sample))
    (z : ℕ → ℝ≥0∞) (v : ℕ → Space d → ℝ) (hv : ∀ n, Continuous (v n))
    (hd : ∀ n, ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (P n) (Z n) s (volume.restrict s) (z n)
        (field (fun x y => ENNReal.ofReal (v n (x-y))) (fun _ _ => 0))
        (interaction (fun x y => ENNReal.ofReal (v n (x-y))) (fun _ _ => 0)))
    (h4 : ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ K)^4 ∂(P n).map (Z n)) ≤ C) :
    ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) ∧
      (∀ F : Measure (Space d) → ℝ, Measurable F → Continuous (fun ξ : LocalConfig d => F ξ.val) →
        (∃ M, ∀ ξ, |F ξ| ≤ M) → Tendsto (fun n => ∫ ξ, F ξ ∂(P (ψ n)).map (Z (ψ n))) atTop
          (𝓝 (∫ ξ, F ξ ∂Q.map readListing))) := by
  let s (n : ℕ) := closedBall (0 : Space d) (n:ℝ)
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_closedBall
  have hbig (K : Set (Space d)) (hk : IsCompact K) : ∀ᶠ n in atTop, K ⊆ s n := by
    obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall (0 : Space d)
    obtain ⟨n,hn⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop n] with m hm'
    exact hr.trans (closedBall_subset_closedBall (hn.le.trans (by exact_mod_cast hm')))
  choose B hp _hkernel hB using fun n => radial_tuple_law (P n) (Z n) (hm n) (hl n) (hs n) (hv n)
    (hd n _ (hs n) isBounded_closedBall)
  haveI : ∀ n, IsProbabilityMeasure (B n) := hp
  haveI : ∀ n, IsProbabilityMeasure ((P n).map (Z n)) := fun n =>
    isProbabilityMeasure_map (hm n).aemeasurable
  have hloc (n : ℕ) : ∀ᵐ ξ ∂(P n).map (Z n), IsLocallyFiniteMeasure ξ :=
    (ae_map_iff (hm n).aemeasurable (measurable_locally_finite_locus d)).mpr (hl n)
  obtain ⟨Q,ψ,hQ,hψ,hq,_,hw⟩ := restrictions_subsequence (fun n => (P n).map (Z n)) hloc s hs hbig B hB h4
  exact ⟨Q,ψ,hQ,hψ,hq,hw⟩

#print axioms dlr_compact_subsequence
end Paper2.Period
