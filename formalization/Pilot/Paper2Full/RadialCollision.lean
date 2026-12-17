import Pilot.Paper2Full.RadialPairEvent
import Pilot.Paper2Full.RadialCounting

/-! An open cylinder bound passes to the limit. Covering the entire
Euclidean diagonal by open sets of arbitrarily small reference mass
excludes collisions of any two distinct slots in finite space. -/
open TopologicalSpace Set MeasureTheory Filter Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped Classical ENNReal Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2400000
variable {d : ℕ}

theorem limit_open_bound {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (hw : ∀ f : X → ℝ, Continuous f → Tendsto (fun n => ∫ u, f u ∂P n)
      atTop (𝓝 (∫ u, f u ∂Q))) {U : Set X} (hu : IsOpen U)
    {c : ℝ≥0∞} (hb : ∀ n, P n U ≤ c) : Q U ≤ c := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  let R : ℕ → ProbabilityMeasure X := fun n => ⟨P n,inferInstance⟩
  let S : ProbabilityMeasure X := ⟨Q,inferInstance⟩
  have ht : Tendsto R atTop (𝓝 S) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => hw f f.continuous
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hu).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb'
  obtain ⟨n,hn⟩ := hb'.exists
  exact hn.trans (hb n)

theorem le_one_of_separate (u : Listings d)
    (h : ∀ i j : ℕ, i ≠ j → u ∉ pairEvent i j (diagonal (Space d))) (x : Space d) :
    readListing u {x} ≤ 1 := by
  rw [readListing,Measure.sum_apply _ (measurableSet_singleton x)]
  have hz (i : ℕ) (hi : u i ≠ OnePoint.some x) : slotMass (u i) {x} = 0 := by
    rw [slotMass_apply (measurableSet_singleton x),indicator_of_not_mem]
    simpa only [image_singleton,mem_singleton_iff] using hi
  by_cases hx : ∃ i, u i = OnePoint.some x
  · obtain ⟨i,hi⟩ := hx
    rw [tsum_eq_single i]
    · simp [hi,slotMass]
    intro j hj
    refine hz j fun he => h j i hj ?_
    exact ⟨(x,x),rfl,Prod.ext he.symm hi.symm⟩
  · simp only [not_exists] at hx
    simp [fun i => hz i (hx i)]

theorem separate_simple (u : Listings d)
    (h : ∀ i j : ℕ, i ≠ j → u ∉ pairEvent i j (diagonal (Space d))) :
    ∃ S : Set (Space d), S.Countable ∧ readListing u = Measure.count.restrict S := by
  apply simple_from_diagonal
  have he (x : Space d) : readListing u {x} - 1 = 0 := tsub_eq_zero_of_le (le_one_of_separate u h x)
  simp only [he, lintegral_zero]

theorem limit_simple_ae [Nonempty (Fin d)]
    (P : ℕ → Measure (Listings d)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure (Listings d)) [IsProbabilityMeasure Q]
    (hw : ∀ f : Listings d → ℝ, Continuous f → Tendsto (fun n => ∫ u, f u ∂P n)
      atTop (𝓝 (∫ u, f u ∂Q))) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hb : ∀ n i j, i ≠ j → ∀ B : Set (Space d × Space d), IsOpen B →
      P n (pairEvent i j B) ≤ c * (volume.prod volume) B) :
    ∀ᵐ u ∂Q, ∃ S : Set (Space d), S.Countable ∧ readListing u = Measure.count.restrict S := by
  let D := diagonal (Space d)
  let μ : Measure (Space d × Space d) := volume.prod volume
  have hD : μ D = 0 := by
    rw [show μ = volume.prod volume from rfl,Measure.prod_apply isClosed_diagonal.measurableSet]
    have he (x : Space d) : Prod.mk x ⁻¹' D = {x} := by
      ext y
      exact eq_comm
    change (∫⁻ x : Space d, volume (Prod.mk x ⁻¹' D)) = 0
    simp only [he,measure_singleton,lintegral_zero]
  haveI : IsLocallyFiniteMeasure (c • μ) := by
    rw [← ENNReal.coe_toNNReal hc]
    exact inferInstanceAs (IsLocallyFiniteMeasure (c.toNNReal • μ))
  have hn (i j : ℕ) : ∀ᵐ u ∂Q, i ≠ j → u ∉ pairEvent i j D := by
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h => False.elim (h hij)
    have hzero : Q (pairEvent i j D) = 0 := by
      apply le_antisymm _ (zero_le _)
      apply le_of_not_gt
      intro hne
      have hlt : (c • μ) D < Q (pairEvent i j D) := by
        rw [Measure.smul_apply,smul_eq_mul,hD,mul_zero]
        exact hne
      obtain ⟨U,hsub,hu,hsmall⟩ := D.exists_isOpen_lt_of_lt _ hlt
      rw [Measure.smul_apply,smul_eq_mul] at hsmall
      exact (not_lt_of_ge (le_trans (measure_mono (show pairEvent i j D ⊆ pairEvent i j U from
        fun _ h => image_mono hsub h)) (limit_open_bound P Q hw (pairEvent_open i j hu)
          (fun n => hb n i j hij U hu)))) hsmall
    have hn : ∀ᵐ u ∂Q, u ∉ pairEvent i j D := by
      rw [ae_iff]
      simpa only [not_not] using hzero
    exact hn.mono fun _ hu _ => hu
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hn i))] with u hu
  exact separate_simple u hu

#print axioms limit_open_bound
#print axioms le_one_of_separate
#print axioms separate_simple
#print axioms limit_simple_ae
end Paper2.Selection
end
