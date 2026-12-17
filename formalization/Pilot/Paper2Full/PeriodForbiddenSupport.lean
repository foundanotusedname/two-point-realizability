import Pilot.Paper2Full.PeriodForbiddenRegion
import Pilot.Paper2Full.PeriodSlotAtoms
import Pilot.Paper2Full.RadialTemplate
import Pilot.Paper2Full.SaturationPacking
import Pilot.Paper2Full.PeriodSimpleVersion

/-!
# Exclusion of all forbidden displacements in a list limit

Open tests in increasing balls, uniformly separated from the distance table,
remove all forbidden ordered pairs simultaneously. Zero distance is forbidden,
so the same argument gives simplicity of the limiting counting measure.
-/
open TopologicalSpace Set Metric Filter Topology MeasureTheory Paper2.WindowGNZ Paper2.Selection
  Paper2.Saturation Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3200000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

theorem open_null_limit {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure X) [IsProbabilityMeasure Q]
    (hw : ∀ f : X → ℝ, Continuous f → Tendsto (fun n => ∫ u, f u ∂P n) atTop (𝓝 (∫ u, f u ∂Q)))
    {U : Set X} (hu : IsOpen U) (hz : Tendsto (fun n => P n U) atTop (𝓝 0)) : Q U = 0 := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  let R : ℕ → ProbabilityMeasure X := fun n => ⟨P n,inferInstance⟩
  let S : ProbabilityMeasure X := ⟨Q,inferInstance⟩
  have ht : Tendsto R atTop (𝓝 S) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => hw f f.continuous
  have h : Q U ≤ liminf (fun n => P n U) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hu
  exact le_antisymm (h.trans_eq hz.liminf_eq) bot_le

theorem forbidden_list_limit (P : ℕ → Measure (Listings d)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure (Listings d)) [IsProbabilityMeasure Q]
    (hw : ∀ f : Listings d → ℝ, Continuous f → Tendsto (fun n => ∫ u, f u ∂P n)
      atTop (𝓝 (∫ u, f u ∂Q))) {D : Set ℝ} (hc : IsClosed D) (hne : D.Nonempty)
    (hb : ∀ i j : ℕ, i ≠ j → ∀ k : ℕ, Tendsto
      (fun n => P n (pairEvent i j (forbiddenRegion D k))) atTop (𝓝 0)) :
    ∀ᵐ u ∂Q, ∀ i j : ℕ, i ≠ j → ∀ x y : Space d,
      u i = OnePoint.some x → u j = OnePoint.some y → dist x y ∈ D := by
  have he (i j k : ℕ) : ∀ᵐ u ∂Q, i ≠ j → u ∉ pairEvent i j (forbiddenRegion D k) := by
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h => False.elim (h hij)
    have h0 : Q (pairEvent i j (forbiddenRegion D k)) = 0 := by
      exact open_null_limit P Q hw (pairEvent_open i j (forbiddenRegion_open D k)) (hb i j hij k)
    have hr : ∀ᵐ u ∂Q, u ∉ pairEvent i j (forbiddenRegion D k) := by
      rw [ae_iff]
      simpa only [not_not] using h0
    exact hr.mono fun _ h _ => h
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (he i j)))] with u hu
  intro i j hij x y hx hy
  apply Classical.byContradiction
  intro h
  obtain ⟨k,hk⟩ := forbiddenRegion_exhausts (x:=x) (y:=y) hc hne h
  exact hu i j k hij ⟨(x,y),hk,Prod.ext hx.symm hy.symm⟩

theorem simple_supported_of_slots [Nonempty (Fin d)] [Nonempty (Fin m)] (hv : generic V)
    (u : Listings d) (h : ∀ i j : ℕ, i ≠ j → ∀ x y : Space d,
      u i = OnePoint.some x → u j = OnePoint.some y → dist x y ∈ DistSet V) :
    (∃ S : Set (Space d), S.Countable ∧ readListing u = Measure.count.restrict S) ∧
    supported V (coordinateAtoms (readListing u)) := by
  obtain ⟨_,b,hb,hlo⟩ := distance_table hv
  have hsep (x : Space d) (i j : ℕ) (hi : u i = OnePoint.some x) (hj : u j = OnePoint.some x) : i = j := by
    by_contra hij
    have ht := h i j hij x x hi hj
    rw [dist_self] at ht
    exact (not_le_of_gt hb) (hlo _ ht)
  refine ⟨simple_of_unique_slots u hsep,?_⟩
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hslot (x : Fin d → ℝ) (hx : x ∈ coordinateAtoms (readListing u)) :
      ∃ i, u i = OnePoint.some (e.symm x) := by
    by_contra! hn
    apply hx
    change readListing u {e.symm x} = 0
    rw [readListing,Measure.sum_apply _ (measurableSet_singleton _)]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    rw [slotMass_apply (measurableSet_singleton _),indicator_of_not_mem]
    simpa only [image_singleton,mem_singleton_iff] using hn i
  intro x hx y hy hxy
  obtain ⟨i,hi⟩ := hslot x hx
  obtain ⟨j,hj⟩ := hslot y hy
  have hij : i ≠ j := by
    rintro rfl
    exact hxy (e.symm.injective (OnePoint.coe_injective (hi.symm.trans hj)))
  have hd : dist (e.symm x) (e.symm y) = Real.sqrt (sizeSq (x-y)) := by
    rw [size_as_sum,EuclideanSpace.dist_eq]
    simp only [Real.dist_eq,sq_abs,Pi.sub_apply]
    rfl
  rw [← hd]
  exact h i j hij _ _ hi hj

#print axioms open_null_limit
#print axioms forbidden_list_limit
#print axioms simple_supported_of_slots
end Paper2.Period
