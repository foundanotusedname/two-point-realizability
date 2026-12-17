import Pilot.Paper2Full.PeriodRestrictionLimit
import Pilot.Paper2Full.RadialListedLaw
import Pilot.Paper2Full.RadialUniformBounds
import Pilot.Paper2Full.RadialVague
import Pilot.Paper2Full.RadialConverge

/-!
# Tightness and weak limits from finite observations

The finite-volume laws may be different at each index. Only a representation
of their restrictions by ordered tuples is used. Fourth moment cutoffs control
the compact list tails simultaneously over all observation balls.
-/
open Set Metric MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
  Paper2.FiniteGNZ Paper2.Selection
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3500000
variable {d : ℕ}

theorem box_listing_tail (P : Measure (Box (Space d))) (L : ℕ → ℕ) :
    P.map slots (safeListings d L)ᶜ ≤
      P.map (fun x => fill 0 x.2) {ξ | ∀ k : ℕ, ξ (countWindow d k) < (L k:ℝ≥0∞)}ᶜ := by
  have hB : MeasurableSet {ξ : Measure (Space d) | ∀ k : ℕ, ξ (countWindow d k) < (L k:ℝ≥0∞)} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt (Measure.measurable_coe measurableSet_closedBall) measurable_const
  have hfill : Measurable (fun x : Box (Space d) => fill 0 x.2) := by
    apply on_strata
    intro n
    exact fill_meas _ n
  rw [Measure.map_apply (slots_measurable d) (safe_closed d L).measurableSet.compl,
    Measure.map_apply hfill hB.compl]
  apply measure_mono
  intro x hx h
  apply hx
  apply slots_safe
  intro k
  have hc : fill 0 x.2 (countWindow d k) < (L k:ℝ≥0∞) := h k
  have he : fill 0 x.2 (countWindow d k) = (localN (countWindow d k) x.2 : ℝ≥0∞) := by
    simpa only [fromOrigin,sub_zero] using
      (view_count 0 x (show MeasurableSet (countWindow d k) from measurableSet_closedBall))
  rw [he] at hc
  change localN (countWindow d k) x.2 < L k
  exact_mod_cast hc

theorem restrictions_tight (P : ℕ → Measure (Measure (Space d)))
    (s : ℕ → Set (Space d)) (hm : ∀ n, MeasurableSet (s n))
    (B : ℕ → Measure (Box (Space d)))
    (hbox : ∀ n, (B n).map (fun x => fill 0 x.2) = (P n).map (fun ξ => ξ.restrict (s n)))
    (h4 : ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ K)^4 ∂P n) ≤ C) (ε : ℝ≥0∞) (he : ε ≠ 0) :
    ∃ L : ℕ → ℕ, ∀ n, (B n).map slots (safeListings d L)ᶜ < ε := by
  obtain ⟨L,_,hset,hlt⟩ := count_cutoffs P (countWindow d) (fun _ => measurableSet_closedBall)
    (fun k => h4 (countWindow d k) (isCompact_closedBall _ _)) he
  refine ⟨L,fun n => lt_of_le_of_lt (box_listing_tail _ L) ?_⟩
  have hres : Measurable (fun ξ : Measure (Space d) => ξ.restrict (s n)) := by
    apply Measure.measurable_of_measurable_coe
    intro T hT
    simp only [Measure.restrict_apply hT]
    exact Measure.measurable_coe (hT.inter (hm n))
  rw [hbox,Measure.map_apply hres hset.compl]
  refine lt_of_le_of_lt (measure_mono ?_) (hlt n)
  intro ξ hx hξ
  exact hx fun k => lt_of_le_of_lt (Measure.restrict_le_self _) (hξ k)

theorem restrictions_subsequence (P : ℕ → Measure (Measure (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    (hl : ∀ n, ∀ᵐ ξ ∂P n, IsLocallyFiniteMeasure ξ)
    (s : ℕ → Set (Space d)) (hm : ∀ n, MeasurableSet (s n))
    (he : ∀ K : Set (Space d), IsCompact K → ∀ᶠ n in atTop, K ⊆ s n)
    (B : ℕ → Measure (Box (Space d))) [∀ n, IsProbabilityMeasure (B n)]
    (hbox : ∀ n, (B n).map (fun x => fill 0 x.2) = (P n).map (fun ξ => ξ.restrict (s n)))
    (h4 : ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ K)^4 ∂P n) ≤ C) :
    ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) ∧
      (∀ f : Listings d → ℝ, Continuous f → Tendsto (fun n => ∫ u, f u ∂(B (ψ n)).map slots)
        atTop (𝓝 (∫ u, f u ∂Q))) ∧
      (∀ F : Measure (Space d) → ℝ, Measurable F → Continuous (fun ξ : LocalConfig d => F ξ.val) →
        (∃ M, ∀ ξ, |F ξ| ≤ M) → Tendsto (fun n => ∫ ξ, F ξ ∂P (ψ n)) atTop
          (𝓝 (∫ ξ, F ξ ∂Q.map readListing))) := by
  let R (n : ℕ) := (B n).map slots
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun n =>
    isProbabilityMeasure_map (slots_measurable d).aemeasurable
  obtain ⟨Q,ψ,hQ,hψ,hw,hb,hq⟩ := listed_law_limit R (restrictions_tight P s hm B hbox h4)
  haveI : IsProbabilityMeasure Q := hQ
  haveI : IsProbabilityMeasure (Q.map readListing) := isProbabilityMeasure_map (readListing_measurable d).aemeasurable
  have hloc : ∀ᵐ ξ ∂Q.map readListing, IsLocallyFiniteMeasure ξ :=
    (ae_map_iff (readListing_measurable d).aemeasurable (measurable_locally_finite_locus d)).mpr hq
  refine ⟨Q,ψ,hQ,hψ,hq,hw,?_⟩
  refine weak_from_expanding_restrictions (fun n => P (ψ n)) (Q.map readListing)
    (fun n => hl (ψ n)) hloc (fun n => s (ψ n)) (fun n => hm (ψ n))
    (fun K hK => hψ.tendsto_atTop.eventually (he K hK)) ?_
  rintro F hf hc ⟨M,hM⟩
  have hs (δ : ℝ≥0∞) (hd : δ ≠ 0) : ∃ K : Set (Listings d), IsClosed K ∧
      Continuous (fun u : K => F (readListing u.val)) ∧ Q Kᶜ < δ ∧ ∀ n, R (ψ n) Kᶜ < δ := by
    obtain ⟨L,hql,hn⟩ := hb δ hd
    refine ⟨safeListings d L,safe_closed d L,?_,hql,fun n => hn (ψ n)⟩
    have ht := hc.comp (continuous_read_safe d L)
    have heq : (fun u : safeListings d L => F (readListing u.val)) =
        (fun ξ : LocalConfig d => F ξ.val) ∘ (fun u : safeListings d L => localize (readListing u.val)) := by
      funext u
      simp only [Function.comp_apply,localize_val (read_locally_finite u.property)]
    rw [heq]
    exact ht
  have hmap (n : ℕ) : (R n).map readListing = (P n).map (fun ξ => ξ.restrict (s n)) := by
    rw [← hbox n]
    exact list_pushforward (B n) id (slots_measurable d)
  have ht := convergence_on_closed_sets (fun n => R (ψ n)) Q hw (F:=fun u => F (readListing u))
    (hf.comp (readListing_measurable d)) (fun u => hM (readListing u)) hs
  rw [integral_map (readListing_measurable d).aemeasurable hf.aestronglyMeasurable]
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← hmap (ψ n)]
  exact (integral_map (readListing_measurable d).aemeasurable hf.aestronglyMeasurable).symm

#print axioms box_listing_tail
#print axioms restrictions_tight
#print axioms restrictions_subsequence
end Paper2.Period
