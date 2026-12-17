import Pilot.Paper1Tail.PlanarLatticeNearest

/-! Measurability of the local nearest-point computation when the set of
available centers is a random subset of the lattice. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1700000
variable {Ω : Type} [MeasurableSpace Ω]

theorem finite_fiber {F : Ω → Finset Site} (h : ∀ a, MeasurableSet {ω | a ∈ F ω}) (s : Finset Site) :
    MeasurableSet {ω | F ω = s} := by
  have he : {ω | F ω = s} = ⋂ a, {ω | a ∈ F ω ↔ a ∈ s} := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro a
  by_cases ha : a ∈ s
  · simp only [ha,iff_true]; exact h a
  · simp only [ha,iff_false]; exact (h a).compl

theorem apply_finite {X : Type} [MeasurableSpace X] {F : Ω → Finset Site}
    (h : ∀ a, MeasurableSet {ω | a ∈ F ω}) (g : Finset Site → X) : Measurable (fun ω => g (F ω)) := by
  intro B _
  have he : (fun ω => g (F ω)) ⁻¹' B = ⋃ s, {ω | F ω = s} ∩ {ω : Ω | g s ∈ B} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun hb => ⟨_,rfl,hb⟩,by rintro ⟨s,hs,hb⟩; rwa [hs]⟩
  rw [he]
  exact MeasurableSet.iUnion fun s => (finite_fiber h s).inter (MeasurableSet.const _)

theorem parent_meas {V : Ω → Site → Prop} (hV : ∀ a, MeasurableSet {ω | V ω a}) (r : ℝ) (x : Site) :
    Measurable fun ω => parent (V ω) r x := by
  apply apply_finite (F:=fun ω => candidates (V ω) r x) _ (fun s => x + first s)
  intro a
  simp only [candidates,mem_filter,Set.setOf_and]
  exact (MeasurableSet.const _).inter (hV _)

theorem read_site {X : Type} [MeasurableSpace X] {x : Ω → Site} (hx : Measurable x)
    {f : Ω → Site → X} (hf : ∀ a, Measurable fun ω => f ω a) : Measurable fun ω => f ω (x ω) := by
  intro B hB
  have he : (fun ω => f ω (x ω)) ⁻¹' B = ⋃ a, {ω | x ω = a} ∩ {ω | f ω a ∈ B} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun hb => ⟨_,rfl,hb⟩,by rintro ⟨a,ha,hb⟩; rwa [ha]⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => (hx (measurableSet_singleton a)).inter (hf a hB)

#print axioms finite_fiber
#print axioms apply_finite
#print axioms parent_meas
#print axioms read_site
end Paper1Tail.Planar.Lattice
end
