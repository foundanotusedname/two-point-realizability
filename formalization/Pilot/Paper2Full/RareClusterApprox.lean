import Pilot.Paper2Full.RareClusterEvents
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Every event can be approximated in probability by an observable on a
single bounded window of an exhaustion. -/
open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal Classical Topology symmDiff
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 320000
variable {E : Type} [MeasurableSpace E] {B : ℕ → Set E}
variable {A C : Set (Measure E)}
variable (P : Measure (Measure E))

def approximable (B : ℕ → Set E) (A : Set (Measure E)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W ∈ windowEvents B, P.real (A ∆ W) < ε

theorem approximable_basic (ha : A ∈ windowEvents B) : approximable P B A := by
  intro ε hε
  exact ⟨A,ha,by simpa using hε⟩

theorem approximable_compl (ha : approximable P B A) : approximable P B Aᶜ := by
  intro ε hε
  obtain ⟨W,hw,h⟩ := ha ε hε
  have he : Aᶜ ∆ Wᶜ = A ∆ W := by ext x; simp only [mem_symmDiff,mem_compl_iff]; tauto
  exact ⟨_,window_compl hw,by rwa [he]⟩

variable [IsFiniteMeasure P]

theorem approximable_union (hm : ∀ i, MeasurableSet (B i)) (hb : Monotone B)
    (ha : approximable P B A) (hc : approximable P B C) : approximable P B (A ∪ C) := by
  intro ε hε
  obtain ⟨W,hw,h⟩ := ha _ (half_pos hε)
  obtain ⟨V,hv,h'⟩ := hc _ (half_pos hε)
  have hu : W ∪ V ∈ windowEvents B := by
    simpa only [compl_inter,compl_compl] using
      window_compl (window_inter hm hb (window_compl hw) (window_compl hv))
  have hsub : (A ∪ C) ∆ (W ∪ V) ⊆ (A ∆ W) ∪ (C ∆ V) := by
    intro x
    simp only [mem_symmDiff,mem_union]
    tauto
  refine ⟨_,hu,(measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt ?_)⟩
  linarith

theorem approximable_iUnion (hm : ∀ i, MeasurableSet (B i)) (hb : Monotone B)
    (f : ℕ → Set (Measure E)) (hf : ∀ i, MeasurableSet (f i))
    (ha : ∀ i, approximable P B (f i)) : approximable P B (⋃ i, f i) := by
  let U := fun n : ℕ => ⋃ i ∈ Finset.range n, f i
  have hu (n : ℕ) : MeasurableSet (U n) := (Finset.range n).measurableSet_biUnion fun i _ => hf i
  have happ (n : ℕ) : approximable P B (U n) := by
    induction n with
    | zero =>
      have he : (∅ : Set (Measure E)) ∈ windowEvents B := ⟨0,∅,MeasurableSet.empty,rfl⟩
      simpa [U] using approximable_basic P he
    | succ n ih =>
      rw [show U (n+1) = f n ∪ U n by simp only [U,Finset.range_add_one,Finset.set_biUnion_insert]]
      exact approximable_union P hm hb (ha n) ih
  have hmono : Monotone U := by
    intro m n h x hx
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,Finset.range_mono h hi,hi'⟩
  have hall : (⋃ i, U i) = ⋃ i, f i := by
    ext x
    simp only [U,mem_iUnion,Finset.mem_range]
    exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨i+1,i,Nat.lt_succ_self _,hi⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ:=P) hmono
  rw [hall] at ht
  have hr := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
  intro ε hε
  have hnear : ∀ᶠ n in atTop, P.real (⋃ i, f i) - ε/2 < P.real (U n) :=
    hr.eventually (lt_mem_nhds (show P.real (⋃ i, f i) - ε/2 < P.real (⋃ i, f i) by linarith))
  obtain ⟨n,hn⟩ := hnear.exists
  obtain ⟨W,hw,h⟩ := happ n _ (half_pos hε)
  have hsub : U n ⊆ ⋃ i, f i := hall ▸ subset_iUnion U n
  have htail : P.real ((⋃ i, f i) ∆ U n) < ε/2 := by
    rw [symmDiff_comm,symmDiff_of_le hsub,measureReal_diff hsub (hu n)]
    linarith
  refine ⟨W,hw,?_⟩
  exact (measureReal_symmDiff_le (μ:=P) (s:=⋃ i, f i) (t:=U n) W).trans_lt (by linarith)

theorem window_approx (hm : ∀ i, MeasurableSet (B i)) (hb : Monotone B)
    (hu : (⋃ i, B i) = univ) (ha : MeasurableSet A) : approximable P B A := by
  refine MeasurableSpace.induction_on_inter (C:=fun S _ => approximable P B S)
    (window_generate hm hb hu) (fun _ h _ h' _ => window_inter hm hb h h') ?_
    (fun _ h => approximable_basic P h) (fun _ _ => approximable_compl P)
    (fun f _ => approximable_iUnion P hm hb f) A ha
  exact approximable_basic P ⟨0,∅,MeasurableSet.empty,rfl⟩

#print axioms approximable
#print axioms approximable_basic
#print axioms approximable_compl
#print axioms approximable_union
#print axioms approximable_iUnion
#print axioms window_approx
end Paper2.Rare.Cox
end
