import Pilot.Paper2Full.RadialInvariant

/-! A fixed translation is continuous for the vague topology. The same
subsequence works for every translated observable. -/
open Set Filter MeasureTheory Paper3.PoissonMarked Paper2.WindowGNZ Paper2.FiniteGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem shift_local (v : Space d) (ξ : LocalConfig d) :
    IsLocallyFiniteMeasure (ξ.val.map (fun z => v+z)) := by
  haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
  let e : Space d ≃ₜ Space d := Homeomorph.addLeft v
  constructor
  intro x
  refine ⟨Metric.closedBall x 1,Metric.closedBall_mem_nhds _ zero_lt_one,?_⟩
  change ξ.val.map e (Metric.closedBall x 1) < ⊤
  rw [Measure.map_apply e.continuous.measurable measurableSet_closedBall]
  exact (e.isCompact_preimage.mpr (isCompact_closedBall x 1)).measure_lt_top

def translateLocal (v : Space d) (ξ : LocalConfig d) : LocalConfig d :=
  ⟨ξ.val.map (fun z => v+z),shift_local v ξ⟩

theorem translateLocal_continuous (v : Space d) : Continuous (translateLocal v) := by
  have he : Topology.IsInducing (signedCoordinates (d:=d)) := ⟨rfl⟩
  apply he.continuous_iff.mpr
  apply continuous_pi
  intro f
  let e : Space d ≃ₜ Space d := Homeomorph.addLeft v
  let g : SignedTest d := ⟨f.val ∘ e,f.property.1.comp e.continuous,
    f.property.2.comp_homeomorph e⟩
  have hh : (fun ξ : LocalConfig d => signedCoordinates (translateLocal v ξ) f) =
      fun ξ => signedCoordinates ξ g := by
    funext ξ
    exact integral_map e.continuous.measurable.aemeasurable f.property.1.aestronglyMeasurable
  change Continuous (fun ξ : LocalConfig d => signedCoordinates (translateLocal v ξ) f)
  rw [hh]
  exact (continuous_apply g).comp he.continuous

theorem invariant_observations (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (P : ℕ → Measure (Box (Space d))) [∀ n, IsProbabilityMeasure (P n)]
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (hm : ∀ n, ∀ a : Space d, (∫⁻ x, (localN (Metric.ball a r) x.2 : ℝ≥0∞)^4 ∂P n) ≤ C) :
    ∃ (Q : Measure (Listings d)) (ψ : ℕ → ℕ), IsProbabilityMeasure Q ∧ StrictMono ψ ∧
      (∀ f : Listings d → ℝ, Continuous f → Tendsto (fun n =>
        ∫ u, f u ∂listedObservation A (ψ n + 1) (P (ψ n))) atTop (𝓝 (∫ u, f u ∂Q))) ∧
      (∀ᵐ u ∂Q, IsLocallyFiniteMeasure (readListing u)) ∧ IsProbabilityMeasure (Q.map readListing) ∧
      ∀ F : Measure (Space d) → ℝ, Measurable F →
        Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
        Tendsto (fun n => ∫ ξ, F ξ ∂observedLaw A (ψ n+1) (P (ψ n))) atTop
          (𝓝 (∫ ξ, F ξ ∂Q.map readListing)) ∧
        ∀ v : Space d, (∫ ξ, F (ξ.map (fun z => v+z)) ∂Q.map readListing) =
          ∫ ξ, F ξ ∂Q.map readListing := by
  obtain ⟨Q,ψ,hQ,hψ,hlaw,hl,hp,hw⟩ := observed_vague_limit A ha P hr hc hm
  refine ⟨Q,ψ,hQ,hψ,hlaw,hl,hp,?_⟩
  rintro F hf ht ⟨B,hB⟩
  exact ⟨hw _ hf ht ⟨B,hB⟩,fun v => limiting_test_invariant A ha P hψ hw v hf ht
    (ht.comp (translateLocal_continuous v)) hB⟩

#print axioms shift_local
#print axioms translateLocal_continuous
#print axioms invariant_observations
end Paper2.Selection
end
