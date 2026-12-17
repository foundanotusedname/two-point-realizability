import Pilot.Paper2Full.PeriodForbiddenSupport
import Pilot.Paper2Full.PeriodListingLimit
import Pilot.Paper2Full.PeriodNoForbidden
import Pilot.Paper2Full.PeriodDistanceClosed

/-! Fourth moments, tightness, simplicity and distance support for one template. -/
open Set Metric Filter Topology MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ
  Paper2.Selection Paper2.Saturation Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 5400000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)] {Ω : Type} [MeasurableSpace Ω]
  {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

theorem dlr_supported_subsequence (hV : generic V)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ℕ → Ω → Measure (Space d)) (hm : ∀ n, Measurable (Z n))
    (hl : ∀ n, ∀ᵐ sample ∂P n, IsLocallyFiniteMeasure (Z n sample))
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (v : ℕ → Space d → ℝ) (hv : ∀ n, Continuous (v n))
    (hr : ∀ n x y, ‖x‖ = ‖y‖ → v n x = v n y)
    (hbad : ∀ n x, ‖x‖ ≤ (a n:ℝ) → (a n:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) →
      v n x = 10*(a n:ℝ)^2)
    (hd : ∀ n, ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples (P n) (Z n) s (volume.restrict s) (ENNReal.ofReal (Real.exp ((a n:ℝ)^2)))
        (field (fun x y => ENNReal.ofReal (v n (x-y))) (fun _ _ => 0)) (repulsion (v n)))
    (h4 : ∀ K : Set (Space d), IsCompact K → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ K)^4 ∂(P n).map (Z n)) ≤ C) :
    ∃ (ψ : ℕ → ℕ) (Q : ProbabilityMeasure (Listings d)) (X : Listings d → Set (Fin d → ℝ)),
      StrictMono ψ ∧ (∀ᵐ u ∂(Q : Measure (Listings d)), supported V (X u)) ∧
      ∃ hx : ∀ u, ∀ K : Set (Fin d → ℝ), IsCompact K → (X u ∩ K).Finite,
        Measurable (fun u => (coordinateConfig (X u) (hx u)).val) ∧
        ∀ F : Measure (Space d) → ℝ, Measurable F → Continuous (fun ξ : LocalConfig d => F ξ.val) →
          (∃ c, ∀ ξ, |F ξ| ≤ c) → Tendsto (fun n => ∫ ξ, F ξ ∂(P (ψ n)).map (Z (ψ n))) atTop
            (𝓝 (∫ ξ, F ξ ∂(Q : Measure (Listings d)).map
              (fun u => (coordinateConfig (X u) (hx u)).val))) := by
  let s (n : ℕ) := closedBall (0 : Space d) (n:ℝ)
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_closedBall
  have hbig (K : Set (Space d)) (hk : IsCompact K) : ∀ᶠ n in atTop, K ⊆ s n := by
    obtain ⟨r,hr'⟩ := hk.isBounded.subset_closedBall (0 : Space d)
    obtain ⟨n,hn⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop n] with k hk'
    exact hr'.trans (closedBall_subset_closedBall (hn.le.trans (by exact_mod_cast hk')))
  haveI : ∀ n, IsFiniteMeasure (volume.restrict (s n)) := by
    intro n
    exact ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  choose B hp hker hB using fun n => radial_tuple_law (P n) (Z n) (hm n) (hl n) (hs n) (hv n)
    (hd n _ (hs n) isBounded_closedBall)
  haveI : ∀ n, IsProbabilityMeasure (B n) := hp
  haveI : ∀ n, IsProbabilityMeasure ((P n).map (Z n)) := fun n =>
    isProbabilityMeasure_map (hm n).aemeasurable
  have hloc (n : ℕ) : ∀ᵐ ξ ∂(P n).map (Z n), IsLocallyFiniteMeasure ξ :=
    (ae_map_iff (hm n).aemeasurable (measurable_locally_finite_locus d)).mpr (hl n)
  obtain ⟨Q,ψ,hQ,hψ,hq,hw,hweak⟩ := restrictions_subsequence (fun n => (P n).map (Z n)) hloc s hs hbig B hB h4
  haveI : IsProbabilityMeasure Q := hQ
  let R (n : ℕ) := (B (ψ n)).map slots
  haveI : ∀ n, IsProbabilityMeasure (R n) := fun _ => isProbabilityMeasure_map (slots_measurable d).aemeasurable
  have hsup := forbidden_list_limit R Q hw (distance_table_closed hV) (distance_table hV).1
    (fun i j hij k => (forbidden_slot_limit P Z hl s B a ha v hv hr hbad hker i j hij k).comp hψ.tendsto_atTop)
  have hboth := hsup.mono (fun u hu => simple_supported_of_slots hV u hu)
  obtain ⟨X,hx,hmeas,_,heq,hX⟩ := simple_coordinate_version (readListing_measurable d) hq
    (hboth.mono fun _ h => h.1)
  have hxgood : ∀ᵐ u ∂Q, supported V (X u) := by
    filter_upwards [hX,hboth] with u hu hboth'
    rw [hu]
    exact hboth'.2
  refine ⟨ψ,⟨Q,hQ⟩,X,hψ,hxgood,hx,hmeas,?_⟩
  intro F hf hc hb
  change Tendsto _ atTop (𝓝 (∫ ξ, F ξ ∂Q.map (fun u => (coordinateConfig (X u) (hx u)).val)))
  rw [heq]
  exact hweak F hf hc hb

#print axioms dlr_supported_subsequence
end Paper2.Period
