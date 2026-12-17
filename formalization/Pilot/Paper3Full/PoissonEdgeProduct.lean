import Pilot.Paper3Full.PoissonEdges
import Pilot.Paper3Full.PoissonSimple
import Pilot.Paper3Full.PoissonProduct
import Mathlib.Algebra.BigOperators.Option

/-! Paper 3. Conditional on a proposal table, assign one uniform per ordered
edge and one extra uniform per target for the independent pass test. An edge
with escape probability g is harmless if its mark is at least 1 - g.
Products below include every proposal, even those that fail their pass tests. -/
open MeasureTheory Finset Filter Paper3.PoissonSimple Paper3.PoissonSweep
open scoped ENNReal Topology
noncomputable section
namespace Paper3.PoissonEdges
variable {E ι κ : Type}

def slots (ω : Table E) (n : ℕ) : Finset (Slot ω) :=
  (range n).sigma (fun i => (univ : Finset (Fin (ω i).1)))

theorem mem_slots (ω : Table E) (n : ℕ) (s : Slot ω) : s ∈ slots ω n ↔ s.1 < n := by
  simp [slots]

theorem slots_exhaust (ω : Table E) : Tendsto (slots ω) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro m n h s hs
    exact (mem_slots ω n s).mpr (((mem_slots ω m s).mp hs).trans_le h)
  · exact fun s => ⟨s.1+1, (mem_slots ω _ s).mpr (Nat.lt_succ_self _)⟩

theorem slots_product (ω : Table E) {g : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    Tendsto (fun n => ∏ s ∈ slots ω n, g (point ω s)) atTop (𝓝 (tableProduct g ω)) := by
  refine (partialProduct_limit hg ω).congr fun n => ?_
  rw [slots, prod_sigma]
  rfl

/-- A cofinal exhaustion of a countable family of independent tests. -/
theorem prob_product [Countable ι] {s : ℕ → Finset ι} (hs : Tendsto s atTop atTop)
    {g : ι → ℝ} (hg : ∀ i, g i ∈ Set.Icc 0 1) {G : ℝ}
    (ht : Tendsto (fun n => ∏ i ∈ s n, g i) atTop (𝓝 G)) :
    law ι {u | ∀ i, 1 - g i ≤ u i} = ENNReal.ofReal G := by
  have h := (countable_survival (fun i => 1 - g i) (fun i => sub_nonneg.mpr (hg i).2)).comp hs
  apply tendsto_nhds_unique h
  refine (ENNReal.tendsto_ofReal ht).congr fun n => ?_
  simp only [Function.comp_apply, sub_sub_cancel]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => (hg i).1

theorem prob_pair_product [Countable ι] {s : ℕ → Finset ι} (hs : Tendsto s atTop atTop)
    {x y : κ} (hxy : x ≠ y) {g f : ι → ℝ} (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hf : ∀ i, f i ∈ Set.Icc 0 1) {G F : ℝ}
    (ht : Tendsto (fun n => ∏ i ∈ s n, g i) atTop (𝓝 G))
    (hu : Tendsto (fun n => ∏ i ∈ s n, f i) atTop (𝓝 F)) :
    law (ι × κ) {u | ∀ i, 1 - g i ≤ u (i,x) ∧ 1 - f i ≤ u (i,y)} =
      ENNReal.ofReal (G * F) := by
  have h := (two_countable x y hxy (fun i => 1 - g i) (fun i => 1 - f i)
    (fun i => sub_nonneg.mpr (hg i).2) (fun i => sub_nonneg.mpr (hf i).2)).comp hs
  apply tendsto_nhds_unique h
  refine (ENNReal.tendsto_ofReal (ht.mul hu)).congr fun n => ?_
  simp only [Function.comp_apply, sub_sub_cancel, prod_mul_distrib]
  rw [ENNReal.ofReal_mul (prod_nonneg (fun i _ => (hg i).1)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hg i).1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hf i).1)]

theorem slot_survival (ω : Table E) {g : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    law (Slot ω) {u | ∀ i, 1 - g (point ω i) ≤ u i} = ENNReal.ofReal (tableProduct g ω) :=
  prob_product (slots_exhaust ω) (fun i => hg (point ω i)) (slots_product ω hg)

theorem slot_pair_survival (ω : Table E) {x y : κ} (hxy : x ≠ y)
    {g f : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1) (hf : ∀ z, f z ∈ Set.Icc 0 1) :
    law (Slot ω × κ) {u | ∀ i, 1 - g (point ω i) ≤ u (i,x) ∧ 1 - f (point ω i) ≤ u (i,y)} =
      ENNReal.ofReal (tableProduct g ω * tableProduct f ω) :=
  prob_pair_product (slots_exhaust ω) hxy (fun i => hg (point ω i)) (fun i => hf (point ω i))
    (slots_product ω hg) (slots_product ω hf)

/-- The source `none` is reserved for a fresh, independent pass test. -/
def test (ω : Table E) (p : ℝ) (g : E → ℝ) (i : Option (Slot ω)) : ℝ :=
  i.elim p (fun s => g (point ω s))

theorem test_mem (ω : Table E) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {g : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1) : ∀ i, test ω p g i ∈ Set.Icc 0 1
  | none => hp
  | some i => hg (point ω i)

theorem tests_exhaust (ω : Table E) :
    Tendsto (fun n => insertNone (slots ω n)) atTop atTop := by
  have h : Tendsto (insertNone (α := Slot ω)) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone insertNone.monotone
    rintro (_ | i)
    · exact ⟨∅,none_mem_insertNone⟩
    · exact ⟨{i},some_mem_insertNone.mpr (mem_singleton_self i)⟩
  exact h.comp (slots_exhaust ω)

theorem tests_product (ω : Table E) (p : ℝ) {g : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    Tendsto (fun n => ∏ i ∈ insertNone (slots ω n), test ω p g i) atTop
      (𝓝 (p * tableProduct g ω)) := by
  refine (tendsto_const_nhds.mul (slots_product ω hg)).congr fun n => ?_
  rw [prod_insertNone]
  rfl

theorem pass_survival (ω : Table E) {g : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    law (Option (Slot ω)) {u | 1 - p ≤ u none ∧ ∀ i, 1 - g (point ω i) ≤ u (some i)} =
      ENNReal.ofReal (p * tableProduct g ω) := by
  simpa only [Option.forall, test, Option.elim_none, Option.elim_some] using
    prob_product (tests_exhaust ω) (test_mem ω hp hg) (tests_product ω p hg)

theorem pass_pair_survival (ω : Table E) {x y : κ} (hxy : x ≠ y)
    {g f : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1) (hf : ∀ z, f z ∈ Set.Icc 0 1)
    {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    law (Option (Slot ω) × κ) {u | (1 - p ≤ u (none,x) ∧ 1 - q ≤ u (none,y)) ∧
      ∀ i, 1 - g (point ω i) ≤ u (some i,x) ∧ 1 - f (point ω i) ≤ u (some i,y)} =
      ENNReal.ofReal ((p * tableProduct g ω) * (q * tableProduct f ω)) := by
  simpa only [Option.forall, test, Option.elim_none, Option.elim_some] using
    prob_pair_product (tests_exhaust ω) hxy (test_mem ω hp hg) (test_mem ω hq hf)
      (tests_product ω p hg) (tests_product ω q hf)

/-- Embed the table in an ambient, fixed set of labels for every sample. -/
theorem key_survival (ω : Table E) {k : Slot ω → κ} (hk : Function.Injective k) (x : κ)
    {g : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    law (Option κ × κ) {u | 1 - p ≤ u (none,x) ∧
      ∀ i, 1 - g (point ω i) ≤ u (some (k i),x)} = ENNReal.ofReal (p * tableProduct g ω) := by
  let j := fun i : Option (Slot ω) => (Option.map k i,x)
  have hj : Function.Injective j := fun _ _ h => Option.map_injective hk (congrArg Prod.fst h)
  let A := {v : Option (Slot ω) → ℝ | 1 - p ≤ v none ∧ ∀ i, 1 - g (point ω i) ≤ v (some i)}
  have hm : MeasurableSet A := by
    change MeasurableSet ({v : Option (Slot ω) → ℝ | 1 - p ≤ v none} ∩
      {v | ∀ i, 1 - g (point ω i) ≤ v (some i)})
    rw [Set.setOf_forall]
    exact ((measurable_pi_apply none) measurableSet_Ici).inter
      (MeasurableSet.iInter fun i => (measurable_pi_apply (some i)) measurableSet_Ici)
  exact ((reindex j hj).measure_preimage hm.nullMeasurableSet).trans (pass_survival ω hg hp)

theorem key_pair_survival (ω : Table E) {k : Slot ω → κ} (hk : Function.Injective k)
    {x y : κ} (hxy : x ≠ y) {g f : E → ℝ} (hg : ∀ z, g z ∈ Set.Icc 0 1)
    (hf : ∀ z, f z ∈ Set.Icc 0 1) {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    law (Option κ × κ) {u | (1 - p ≤ u (none,x) ∧ ∀ i, 1 - g (point ω i) ≤ u (some (k i),x)) ∧
      (1 - q ≤ u (none,y) ∧ ∀ i, 1 - f (point ω i) ≤ u (some (k i),y))} =
      ENNReal.ofReal ((p * tableProduct g ω) * (q * tableProduct f ω)) := by
  let j := fun e : Option (Slot ω) × κ => (Option.map k e.1,e.2)
  have hj : Function.Injective j := fun _ _ h =>
    Prod.ext (Option.map_injective hk (congrArg Prod.fst h)) (congrArg (fun z : Option κ × κ => z.2) h)
  let A := {v : Option (Slot ω) × κ → ℝ | (1 - p ≤ v (none,x) ∧ 1 - q ≤ v (none,y)) ∧
    ∀ i, 1 - g (point ω i) ≤ v (some i,x) ∧ 1 - f (point ω i) ≤ v (some i,y)}
  have hm : MeasurableSet A := by
    change MeasurableSet ({v : Option (Slot ω) × κ → ℝ | 1 - p ≤ v (none,x) ∧ 1 - q ≤ v (none,y)} ∩
      {v | ∀ i, 1 - g (point ω i) ≤ v (some i,x) ∧ 1 - f (point ω i) ≤ v (some i,y)})
    rw [Set.setOf_forall]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
    · exact ((measurable_pi_apply (none,x)) measurableSet_Ici).inter
        ((measurable_pi_apply (none,y)) measurableSet_Ici)
    · exact ((measurable_pi_apply (some i,x)) measurableSet_Ici).inter
        ((measurable_pi_apply (some i,y)) measurableSet_Ici)
  refine Eq.trans ?_ (((reindex j hj).measure_preimage hm.nullMeasurableSet).trans
    (pass_pair_survival ω hxy hg hf hp hq))
  apply congrArg (law (Option κ × κ))
  ext u
  simp only [A, j, Set.mem_setOf_eq, Set.mem_preimage, forall_and, and_and_and_comm]
  rfl

#print axioms slots
#print axioms mem_slots
#print axioms slots_exhaust
#print axioms slots_product
#print axioms prob_product
#print axioms prob_pair_product
#print axioms slot_survival
#print axioms slot_pair_survival
#print axioms test
#print axioms test_mem
#print axioms tests_exhaust
#print axioms tests_product
#print axioms pass_survival
#print axioms pass_pair_survival
#print axioms key_survival
#print axioms key_pair_survival
end Paper3.PoissonEdges
end
