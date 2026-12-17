import Pilot.Paper2Full.RareClusterLocal
import Pilot.Paper2Full.RareClusterPoisson

/-! Restrictions of a projected Poisson table on disjoint Borel windows are
independent as random measures. No restriction to bounded windows is needed. -/
open MeasureTheory ProbabilityTheory Set
open Paper3.PoissonPartition Paper3.PoissonMarked Paper3.PoissonSimple
open Paper3.PoissonVoid Paper3.PoissonSweep Paper3.PoissonSample
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 240000
variable {d : ℕ} {ι : Type} {A : Set (Space d)} {l r : Space d → ℝ}
variable {ω η : Noise d}

theorem restrict_measurable (ha : MeasurableSet A) :
    Measurable (fun μ : Measure (Space d) => μ.restrict A) := by
  refine Measure.measurable_of_measurable_coe _ fun B hb => ?_
  simp_rw [Measure.restrict_apply hb]
  exact Measure.measurable_coe (hb.inter ha)

theorem atom_zero {μ : Measure (Space d)} {S : Set (Space d)}
    (he : μ = Measure.count.restrict S) (x : Space d) : μ {x} = 0 ↔ x ∉ S := by
  rw [he,Measure.restrict_apply (measurableSet_singleton _)]
  by_cases hx : x ∈ S
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hx),Measure.count_singleton]
    simp [hx]
  · have hz : ({x} : Set (Space d)) ∩ S = ∅ := by ext u; simp; aesop
    simp [hz,hx]

theorem draw_agree (ha : MeasurableSet A) (hl : Measurable l) (hr : Measurable r)
    (he : ∀ x ∈ A, l x = r x)
    (ho : Function.Injective (fun s : Slot ω => (point ω s).1))
    (ht : Function.Injective (fun s : Slot η => (point η s).1))
    (hq : range (point ω) ∩ (Prod.fst ⁻¹' A) = range (point η) ∩ (Prod.fst ⁻¹' A)) :
    (draw l ω).restrict A = (draw r η).restrict A := by
  obtain ⟨S,_,hs⟩ := draw_simple l ho
  obtain ⟨T,_,ht'⟩ := draw_simple r ht
  have heq (x : Space d) (hx : x ∈ A) : draw l ω {x} = 0 ↔ draw r η {x} = 0 := by
    have hm := measurableSet_singleton x
    have hsub : subgraph l {x} ⊆ Prod.fst ⁻¹' A := by
      intro a ha'
      change a.1 ∈ A
      rw [mem_singleton_iff.mp ha'.2]
      exact hx
    have hrange : subgraph l {x} = subgraph r {x} := by
      ext a
      simp only [subgraph,mem_setOf_eq,mem_singleton_iff]
      by_cases h : a.1 = x <;> simp [h,he x hx]
    rw [subgraph_count hl hm,subgraph_count hr hm,← avoid_count (subgraph_meas hl hm),
      ← avoid_count (subgraph_meas hr hm),avoid_iff,avoid_iff,← hrange]
    rw [Set.disjoint_left,Set.disjoint_left]
    constructor
    · intro h a h1 h2
      exact h (show a ∈ range (point ω) from
        (show a ∈ range (point ω) ∩ (Prod.fst ⁻¹' A) by rw [hq]; exact ⟨h1,hsub h2⟩).1) h2
    · intro h a h1 h2
      exact h (show a ∈ range (point η) from
        (show a ∈ range (point η) ∩ (Prod.fst ⁻¹' A) by rw [← hq]; exact ⟨h1,hsub h2⟩).1) h2
  have hst : A ∩ S = A ∩ T := by
    ext x
    by_cases hx : x ∈ A
    · have h := heq x hx
      rw [atom_zero hs,atom_zero ht',not_iff_not] at h
      simp [hx,h]
    · simp [hx]
  rw [hs,ht',Measure.restrict_restrict ha,Measure.restrict_restrict ha,hst]

theorem window_independent (hd : 0 < d) (hl : Measurable l) {D : ι → Set (Space d)}
    (hD : ∀ i, MeasurableSet (D i)) (hdis : Pairwise (fun i j => Disjoint (D i) (D j))) :
    iIndepFun (fun i (ω : Noise d) => (draw l ω).restrict (D i)) (law d) := by
  haveI : IsLocallyFiniteMeasure (intensity d) := by unfold intensity; infer_instance
  let W := fun i => (Prod.fst : SpaceTime d → Space d) ⁻¹' D i
  have hm (i : ι) : MeasurableSet (W i) := measurable_fst (hD i)
  have hw : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdis hij) hi hj
  refine local_independence (intensity d) (ae_simple d hd) hm hw _ ?_ ?_
  · exact fun i => (restrict_measurable (hD i)).comp (fixed_meas hl)
  · intro i ω η ho ht hq
    exact draw_agree (hD i) hl hl (fun _ _ => rfl) ho.1 ht.1 hq

#print axioms restrict_measurable
#print axioms atom_zero
#print axioms draw_agree
#print axioms window_independent
end Paper2.Rare.Cox
end
