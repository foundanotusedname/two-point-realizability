import Pilot.Paper1Tail.PlanarCountField

/-! Joint measurability for countably many lattice nodes, random incoming
sets and random levels. Membership events suffice for the incoming sets. -/
open MeasureTheory Finset
noncomputable section
namespace Paper1Tail.Planar.Lattice.Field
set_option maxHeartbeats 1700000
variable {Ω : Type} [MeasurableSpace Ω]

theorem random_sum_meas {I : Type} [Countable I] {s : Ω → Finset I} {f : Ω → I → ℝ}
    (hs : ∀ i, MeasurableSet {z | i ∈ s z}) (hf : ∀ i, Measurable fun z => f z i) :
    Measurable (fun z => ∑ i ∈ s z, f z i) := by
  have ht (t : Finset I) : MeasurableSet {z | s z = t} := by
    have he : {z | s z = t} = ⋂ i, {z | i ∈ s z ↔ i ∈ t} := by
      ext z
      simp only [Set.mem_setOf_eq,Finset.ext_iff,Set.mem_iInter]
    rw [he]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ t
    · simp only [hi,iff_true]; exact hs i
    · simp only [hi,iff_false]; exact (hs i).compl
  intro E hE
  have he : (fun z => ∑ i ∈ s z, f z i) ⁻¹' E =
      ⋃ t : Finset I, {z | s z = t} ∩ {z | (∑ i ∈ t, f z i) ∈ E} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨t,h,h'⟩; rwa [h]⟩
  rw [he]
  exact MeasurableSet.iUnion fun t => (ht t).inter ((Finset.measurable_sum t (fun i _ => hf i)) hE)

variable (k : ℕ) {L : Ω → N → ℕ} {P : Ω → N → Finset N} {β : Ω → N → N → ℝ}
  {b V ω : Ω → N → ℝ} (hL : ∀ i, Measurable fun z => L z i)
  (hP : ∀ i j, MeasurableSet {z | j ∈ P z i}) (hβ : ∀ i j, Measurable fun z => β z i j)
  (hb : ∀ i, Measurable fun z => b z i) (hv : ∀ i, Measurable fun z => V z i)
  (hw : ∀ i, Measurable fun z => ω z i)
include hP hβ hb hv hw

theorem stage_meas (n : ℕ) (i : N) :
    Measurable fun z => stage k (P z) (β z) (b z) (V z) (ω z) n i := by
  induction n generalizing i with
  | zero => simp only [stage]; exact error_meas k (hb i) (hv i) (hw i)
  | succ n ih =>
    simp only [stage]
    exact error_meas k ((hb i).sub (random_sum_meas (s:=fun z => P z i)
      (f:=fun z j => β z j i * stage k (P z) (β z) (b z) (V z) (ω z) n j)
      (hP i) (fun j => (hβ j i).mul (ih j)))) (hv i) (hw i)

include hL

theorem noise_meas (i : N) :
    Measurable fun z => noise k (L z) (P z) (β z) (b z) (V z) i (ω z) := by
  have h : Measurable fun z : Ω × ℕ => stage k (P z.1) (β z.1) (b z.1) (V z.1) (ω z.1) z.2 i :=
    measurable_from_prod_countable (fun n => stage_meas k hP hβ hb hv hw n i)
  exact h.comp (measurable_id.prodMk (hL i))

theorem load_meas (i : N) :
    Measurable fun z => load k (L z) (P z) (β z) (b z) (V z) i (ω z) :=
  (hb i).sub (random_sum_meas (s:=fun z => P z i)
    (f:=fun z j => β z j i * noise k (L z) (P z) (β z) (b z) (V z) j (ω z))
    (hP i) (fun j => (hβ j i).mul (noise_meas k hL hP hβ hb hv hw j)))

theorem count_meas (a : Site) :
    Measurable fun z => Planar.count k (L z) (P z) (β z) (b z) (V z) (fiber a) (ω z) :=
  Finset.measurable_sum _ fun i _ => (load_meas k hL hP hβ hb hv hw i).add
    (noise_meas k hL hP hβ hb hv hw i)

#print axioms random_sum_meas
#print axioms stage_meas
#print axioms noise_meas
#print axioms load_meas
#print axioms count_meas
end Paper1Tail.Planar.Lattice.Field
end
