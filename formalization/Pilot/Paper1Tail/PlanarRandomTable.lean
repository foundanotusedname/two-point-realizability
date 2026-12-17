import Pilot.Paper1Tail.PlanarSlots

/-! Measurability of a vote with a random finite pool and varying real
weights. Only the membership events of the finite pool are needed. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar
variable {Ω I : Type} [MeasurableSpace Ω] [Countable I] [MeasurableSpace I]
  [MeasurableSingletonClass I] {d : Ω → I} {s : Ω → Finset I} {w : Ω → I → ℝ} {u : Ω → ℝ}

theorem random_table_meas (hd : Measurable d) (hs : ∀ i, MeasurableSet {ω | i ∈ s ω})
    (hw : ∀ i, Measurable (fun ω => w ω i)) (hu : Measurable u) :
    Measurable (fun ω => table (d ω) (s ω) (w ω) (u ω)) := by
  have he (t : Finset I) : MeasurableSet {ω | s ω = t} := by
    have hh : {ω | s ω = t} = ⋂ i, {ω | i ∈ s ω ↔ i ∈ t} := by
      ext ω
      simp only [Set.mem_setOf_eq,Finset.ext_iff,Set.mem_iInter]
    rw [hh]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ t
    · simp only [hi,iff_true]; exact hs i
    · simp only [hi,iff_false]; exact (hs i).compl
  have hf (t : Finset I) (x : I) : Measurable (fun ω => table x t (w ω) (u ω)) := by
    have hm : Measurable (fun ω => ∑ i ∈ t, w ω i) := Finset.measurable_sum _ (fun i _ => hw i)
    exact pick_meas x t (p:=fun ω i => w ω i / ∑ j ∈ t, w ω j) (fun i => (hw i).div hm) hu
  intro E hE
  have h : (fun ω => table (d ω) (s ω) (w ω) (u ω)) ⁻¹' E =
      ⋃ t : Finset I, ⋃ x : I, ({ω | s ω = t} ∩ {ω | d ω = x}) ∩
        {ω | table x t (w ω) (u ω) ∈ E} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun hω => ⟨s ω,d ω,⟨rfl,rfl⟩,hω⟩,by rintro ⟨t,x,⟨ht,hx⟩,hω⟩; rwa [ht,hx]⟩
  rw [h]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun x =>
    ((he t).inter (hd (measurableSet_singleton x))).inter (hf t x hE)

theorem stopping_meas (E : ℕ → Ω → Prop) (hE : ∀ n, MeasurableSet {ω | E n ω}) :
    Measurable (fun ω => if h : ∃ j, E j ω then Nat.find h else 0) := by
  have hm : MeasurableSet {ω | ∃ j, E j ω} := by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion hE
  apply measurable_to_countable'
  intro n
  have he : {ω | (if h : ∃ j, E j ω then Nat.find h else 0) = n} =
      ({ω | E n ω} ∩ ⋂ j : ℕ, ⋂ _ : j < n, {ω | E j ω}ᶜ) ∪
      ({ω | ∃ j, E j ω}ᶜ ∩ {ω | 0 = n}) := by
    ext ω
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
    by_cases h : ∃ j, E j ω
    · simp only [dif_pos h,h,not_true_eq_false,false_and,or_false]
      exact Nat.find_eq_iff h
    · have hh : ¬E n ω := fun hn => h ⟨n,hn⟩
      simp [h,hh]
  change MeasurableSet {ω | (if h : ∃ j, E j ω then Nat.find h else 0) = n}
  rw [he]
  exact ((hE n).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (hE j).compl)).union (hm.compl.inter (MeasurableSet.const _))

variable {P : Type} [Countable P] [MeasurableSpace P] [MeasurableSingletonClass P]
  {p : Ω → ℕ → P} {a : Ω → ℕ → I} {S : Ω → ℕ → Finset I} {V : Ω → ℕ → I → ℝ}

theorem joint_slot_meas (hp : ∀ n, Measurable (fun ω => p ω n)) (ha : ∀ n, Measurable (fun ω => a ω n))
    (hs : ∀ n i, MeasurableSet {ω | i ∈ S ω n}) (hw : ∀ n i, Measurable (fun ω => V ω n i))
    (c : Fin 4) : Measurable (fun z : Ω × Pool P => slot (p z.1) (a z.1) (S z.1) (V z.1) c z.2) := by
  let E (n : ℕ) (z : Ω × Pool P) := fails (a z.1) (S z.1) (V z.1) n (readLine (p z.1) c z.2)
  refine stopping_meas E (fun n => ?_)
  have hu : Measurable (fun z : Ω × Pool P => z.2 (c,n,p z.1 n)) := by
    have hh : Measurable (fun z : Pool P × P => z.1 (c,n,z.2)) :=
      measurable_from_prod_countable (fun y => measurable_pi_apply (c,n,y))
    exact hh.comp (measurable_snd.prodMk ((hp n).comp measurable_fst))
  have hd := (ha n).comp (show Measurable (fun z : Ω × Pool P => z.1) from measurable_fst)
  have hm := random_table_meas (s:=fun z : Ω × Pool P => S z.1 n) (w:=fun z => V z.1 n)
    hd (fun i => measurable_fst (hs n i)) (fun i => (hw n i).comp measurable_fst) hu
  have heq : MeasurableSet {z : Ω × Pool P | table (a z.1 n) (S z.1 n) (V z.1 n) (z.2 (c,n,p z.1 n)) = a z.1 n} := by
    have he : {z : Ω × Pool P | table (a z.1 n) (S z.1 n) (V z.1 n) (z.2 (c,n,p z.1 n)) = a z.1 n} =
        ⋃ i : I, {z : Ω × Pool P | table (a z.1 n) (S z.1 n) (V z.1 n) (z.2 (c,n,p z.1 n)) = i} ∩ {z | a z.1 n = i} := by
      ext z
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
      exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨i,hi,hi'⟩; exact hi.trans hi'.symm⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => (hm (measurableSet_singleton i)).inter (hd (measurableSet_singleton i))
  exact heq.compl

#print axioms random_table_meas
#print axioms stopping_meas
#print axioms joint_slot_meas
end Paper1Tail.Planar
end
