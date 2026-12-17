import Pilot.Paper3Full.PoissonSimple
import Pilot.Paper3Full.PoissonEdges
import Pilot.Paper3Full.PoissonExponent

/-! One independent mark per target and one per directed pair. Indexing by
window number and within-window position gives a fixed probability space. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSample Paper3.PoissonSimple
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
abbrev Key := ℕ × ℕ
abbrev Edge := Option Key × Key
abbrev Marks := Edge → ℝ
abbrev marks := PoissonEdges.law Edge
attribute [local instance] PoissonEdges.law_prob
abbrev Sample (E : Type) := Table E × Marks
variable {E : Type}

def key {ω : Table E} (s : Slot ω) : Key := (s.1,s.2.val)

theorem key_inj (ω : Table E) : Function.Injective (key (ω:=ω)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  obtain rfl : i = k := congrArg Prod.fst h
  obtain rfl : j = l := Fin.ext (congrArg Prod.snd h)
  rfl

def test (p : E → ℝ) (g : E → E → ℝ) (ω : Table E) (s : Slot ω) (u : Marks) : Prop :=
  1 - p (point ω s) ≤ u (none,key s) ∧
  ∀ t : Slot ω, 1 - g (point ω s) (point ω t) ≤ u (some (key t),key s)

def pass (p : E → ℝ) (g : E → E → ℝ) (k : Key) (a : E) (z : Sample E) : Prop :=
  1 - p a ≤ z.2 (none,k) ∧ ∀ i : ℕ, ∀ j : Fin (z.1 i).1,
    1 - g a ((z.1 i).2 j) ≤ z.2 (some (i,j.val),k)

theorem pass_iff (p : E → ℝ) (g : E → E → ℝ) (ω : Table E) (s : Slot ω) (u : Marks) :
    pass p g (key s) (point ω s) (ω,u) ↔ test p g ω s u := by
  exact and_congr_right fun _ => ⟨fun h t => h t.1 t.2,fun h i j => h ⟨i,j⟩⟩

variable [MeasurableSpace E] [Nonempty E]

abbrev sampleLaw (ν : Measure E) [SigmaFinite ν] := (processLaw ν).prod marks

theorem sample_prob (ν : Measure E) [SigmaFinite ν] : IsProbabilityMeasure (sampleLaw ν) := by
  unfold sampleLaw marks
  infer_instance

theorem all_batch {W : Type} [MeasurableSpace W] {P : W → Batch E → Prop}
    (hm : ∀ n : ℕ, MeasurableSet {q : W × (Fin n → E) | P q.1 ⟨n,q.2⟩}) :
    MeasurableSet {q : W × Batch E | P q.1 q.2} := by
  classical
  have h : Measurable ({q : W × Batch E | P q.1 q.2}.indicator (fun _ => (1:ℝ))) := by
    apply product_batch
    intro n
    exact measurable_const.indicator (hm n)
  simpa only [Set.preimage, Set.mem_singleton_iff, Set.indicator_apply, Set.mem_setOf_eq,
    ite_eq_left_iff, zero_ne_one, imp_false,not_not] using h (measurableSet_singleton (1:ℝ))

theorem measurable_pass {p : E → ℝ} {g : E → E → ℝ} (hp : Measurable p)
    (hg : Measurable (Function.uncurry g)) (k : Key) :
    MeasurableSet {q : E × Sample E | pass p g k q.1 q.2} := by
  let P (i : ℕ) (q : E × Sample E) (z : Batch E) := ∀ j : Fin z.1,
    1 - g q.1 (z.2 j) ≤ q.2.2 (some (i,j.val),k)
  have hm (i : ℕ) : MeasurableSet {q : E × Sample E | P i q (q.2.1 i)} := by
    have ha : MeasurableSet {q : (E × Sample E) × Batch E | P i q.1 q.2} := by
      apply all_batch (P:=P i)
      intro n
      change MeasurableSet {q : (E × Sample E) × (Fin n → E) | ∀ j : Fin n,
        1 - g q.1.1 (q.2 j) ≤ q.1.2.2 (some (i,j.val),k)}
      rw [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_le (measurable_const.sub (hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)))) ((measurable_pi_apply (some (i,j.val),k)).comp
          ((measurable_snd.comp measurable_snd).comp measurable_fst))
    exact (measurable_id.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))) ha
  change MeasurableSet ({q : E × Sample E | 1 - p q.1 ≤ q.2.2 (none,k)} ∩
    {q | ∀ i, P i q (q.2.1 i)})
  rw [Set.setOf_forall]
  exact (measurableSet_le (measurable_const.sub (hp.comp measurable_fst))
    ((measurable_pi_apply (none,k)).comp (measurable_snd.comp measurable_snd))).inter
    (MeasurableSet.iInter hm)

#print axioms key_inj
#print axioms pass_iff
#print axioms sample_prob
#print axioms all_batch
#print axioms measurable_pass
end Paper3.PoissonMarked
end
