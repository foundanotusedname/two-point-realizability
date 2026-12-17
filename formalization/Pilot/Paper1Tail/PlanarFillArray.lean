import Pilot.Paper1Full.Conservation

/-! Reindex countable arrays of labels supplied at the physical sites.
Finite cylinders are grouped by the site coordinate. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 2400000
variable {I J A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]

def flat (w : I → J → A) (k : I × J) := w k.1 k.2

theorem flat_meas : Measurable (flat (I:=I) (J:=J) (A:=A)) :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)

theorem flat_law (I J : Type) :
    MeasurePreserving flat (iid (iid μ J) I) (iid μ (I × J)) := by
  classical
  refine ⟨flat_meas,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  let S := s.image Prod.fst
  let T (i : I) := (s.filter fun k => k.1 = i).image Prod.snd
  have hT (i j) : j ∈ T i ↔ (i,j) ∈ s := by
    simp [T]
  let D (i : I) := Set.pi (↑(T i)) (fun j => t (i,j))
  have hm (i : I) (j : J) (hj : j ∈ T i) : MeasurableSet (t (i,j)) := ht _ ((hT i j).mp hj)
  have he : flat ⁻¹' Set.pi (↑s) t = Set.pi (↑S) D := by
    ext w
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,D,flat,hT]
    exact ⟨fun h i _ j hj => h (i,j) hj,fun h k hk => h k.1 (mem_image_of_mem _ hk) k.2 hk⟩
  rw [Measure.map_apply flat_meas (MeasurableSet.pi s.countable_toSet ht),he,
    Measure.infinitePi_pi _ (fun i _ => MeasurableSet.pi (T i).countable_toSet (hm i)),
    ← prod_fiberwise_of_maps_to (s:=s) (t:=S) (g:=Prod.fst) (fun _ => mem_image_of_mem _)]
  refine prod_congr rfl fun i _ => ?_
  rw [Measure.infinitePi_pi _ (hm i)]
  refine (prod_image (f:=fun j => μ (t (i,j))) ?_).trans (prod_congr rfl fun k hk => ?_)
  · intro k hk l hl h
    exact Prod.ext ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm) h
  · rw [← (mem_filter.mp hk).2,Prod.mk.eta]

theorem flatten_as {K : Type} (g : K → I × J) (hg : Function.Injective g) :
    MeasurePreserving (fun w : I → J → A => fun k => w (g k).1 (g k).2)
      (iid (iid μ J) I) (iid μ K) :=
  (show MeasurePreserving (fun v : I × J → A => v ∘ g) (iid μ (I × J)) (iid μ K) from
    ⟨measurable_pi_lambda _ fun k => measurable_pi_apply (g k),injective_law μ g hg⟩).comp
      (flat_law μ I J)

theorem transpose_law (I J : Type) :
    MeasurePreserving (fun w : I → J → A => fun j i => w i j) (iid (iid μ J) I) (iid (iid μ I) J) := by
  have hm : Measurable (fun w : I → J → A => fun j i => w i j) :=
    measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  refine ⟨hm,?_⟩
  let g := fun v : J × I → A => fun j i => v (j,i)
  have hg : Measurable g := measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i =>
    measurable_pi_apply (j,i)
  have hf := congrArg (Measure.map g) (flatten_as μ (Equiv.prodComm J I) (Equiv.prodComm J I).injective).map_eq
  rw [Measure.map_map hg (flatten_as μ (Equiv.prodComm J I) (Equiv.prodComm J I).injective).measurable,
    ← (flat_law μ J I).map_eq,Measure.map_map hg flat_meas] at hf
  exact hf.trans Measure.map_id

#print axioms flat_meas
#print axioms flat_law
#print axioms flatten_as
#print axioms transpose_law
end Paper1Tail.PlanarFill
end
