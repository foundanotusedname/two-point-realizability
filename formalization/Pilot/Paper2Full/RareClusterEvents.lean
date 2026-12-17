import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Local events generate the measurable space of random measures. -/
open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Rare.Cox
set_option maxHeartbeats 300000
variable {E : Type} [MeasurableSpace E]

def windowEvents (B : ℕ → Set E) : Set (Set (Measure E)) :=
  {A | ∃ n : ℕ, ∃ S : Set (Measure E), MeasurableSet S ∧
    A = (fun μ : Measure E => μ.restrict (B n)) ⁻¹' S}

theorem window_map {B : Set E} (hb : MeasurableSet B) :
    Measurable (fun μ : Measure E => μ.restrict B) := by
  refine Measure.measurable_of_measurable_coe _ fun A ha => ?_
  simp_rw [Measure.restrict_apply ha]
  exact Measure.measurable_coe (ha.inter hb)

variable {B : ℕ → Set E} {A C : Set (Measure E)}

theorem window_larger (hm : ∀ i, MeasurableSet (B i)) (hb : Monotone B)
    (ha : A ∈ windowEvents B) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ S : Set (Measure E), MeasurableSet S ∧
      A = (fun μ : Measure E => μ.restrict (B m)) ⁻¹' S := by
  obtain ⟨n,S,hs,rfl⟩ := ha
  refine ⟨n,fun m h => ⟨_,window_map (hm n) hs,?_⟩⟩
  ext μ
  simp only [mem_preimage,Measure.restrict_restrict (hm n),inter_eq_left.mpr (hb h)]

theorem window_inter (hm : ∀ i, MeasurableSet (B i)) (hb : Monotone B)
    (ha : A ∈ windowEvents B) (hc : C ∈ windowEvents B) : A ∩ C ∈ windowEvents B := by
  obtain ⟨n,hn⟩ := window_larger hm hb ha
  obtain ⟨m,hm'⟩ := window_larger hm hb hc
  obtain ⟨S,hs,rfl⟩ := hn (max n m) (le_max_left _ _)
  obtain ⟨T,ht,rfl⟩ := hm' (max n m) (le_max_right _ _)
  exact ⟨_,_,hs.inter ht,rfl⟩

theorem window_compl (ha : A ∈ windowEvents B) : Aᶜ ∈ windowEvents B := by
  obtain ⟨n,S,hs,rfl⟩ := ha
  exact ⟨n,_,hs.compl,rfl⟩

theorem window_generate (hm : ∀ i, MeasurableSet (B i)) (hb : Monotone B)
    (hu : (⋃ i, B i) = univ) :
    (inferInstance : MeasurableSpace (Measure E)) = generateFrom (windowEvents B) := by
  apply le_antisymm
  · suffices h : @Measurable (Measure E) (Measure E) (generateFrom (windowEvents B))
        (inferInstance : MeasurableSpace (Measure E)) id from fun _ hs => h hs
    refine Measure.measurable_of_measurable_coe _ fun S hs => ?_
    have hsup (μ : Measure E) : μ S = ⨆ n, μ (S ∩ B n) := by
      have ht : Monotone (fun n => S ∩ B n) := fun _ _ h => inter_subset_inter_right _ (hb h)
      rw [← ht.measure_iUnion (μ:=μ),← inter_iUnion,hu,inter_univ]
    change @Measurable (Measure E) ℝ≥0∞ (generateFrom (windowEvents B)) _ (fun μ => μ S)
    simp_rw [hsup]
    apply Measurable.iSup
    intro n
    have hr : @Measurable (Measure E) (Measure E) (generateFrom (windowEvents B))
        (inferInstance : MeasurableSpace (Measure E)) (fun μ => μ.restrict (B n)) :=
      fun T ht => measurableSet_generateFrom (show _ ∈ windowEvents B from ⟨n,T,ht,rfl⟩)
    simpa only [Function.comp_def,Measure.restrict_apply hs] using (Measure.measurable_coe hs).comp hr
  · refine generateFrom_le ?_
    rintro _ ⟨n,S,hs,rfl⟩
    exact window_map (hm n) hs

#print axioms windowEvents
#print axioms window_map
#print axioms window_larger
#print axioms window_inter
#print axioms window_compl
#print axioms window_generate
end Paper2.Rare.Cox
end
