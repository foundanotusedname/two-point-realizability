import Pilot.Paper1Tail.PlanarFillRead
import Pilot.Paper1Tail.PlanarFillExact
import Pilot.Paper1Boxes.Averaging

/-! The filling step is an iid factor. Output sites use independent
uniform subsets at the selected centers. The displacement radius is
unchanged when the original read includes the center. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Closure
open Paper1Full.Conservation (shift)
open Paper1.Closure.Tiling (tr)
open Paper1.Boxes.Mixed (realBit kernel)
noncomputable section
namespace Paper1Tail.PlanarFill
set_option maxHeartbeats 1800000
local instance iidSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance iidSingle (N : ℕ) : MeasurableSingletonClass (Finset (Fin N)) := AllMarks.valueSingle N
local instance iidCellSpace (d : ℕ) : MeasurableSpace (Finset (Grid d)) := ⊤
variable {d : ℕ} {B : Type} [MeasurableSpace B] {ν : Measure B} [IsProbabilityMeasure ν]
  {owner : (Grid d → B) → Grid d → Grid d}
  {cell : (Grid d → B) → Grid d → Finset (Grid d)}
  {total : (Grid d → B) → Grid d → ℝ}
  {r : (Grid d → B) → ℕ}

abbrev source (ν : Measure B) := ν.prod AllMarks.source

theorem ranks_independent (j : Grid d → AllMarks.Index) :
    ProbabilityTheory.iIndepFun (fun c => fun w : Marks d => w c (j c)) (law d) :=
  (independent_labels AllMarks.source (Grid d)).comp (γ:=fun i => AllMarks.Value (j i))
    (fun i z => z (j i)) (fun i => measurable_pi_apply (j i))

theorem split (ν : Measure B) [IsProbabilityMeasure ν] (d : ℕ) :
    MeasurePreserving (fun w : Input d B => (Prod.fst ∘ w,Prod.snd ∘ w))
      (iid (source ν) (Grid d)) ((iid ν (Grid d)).prod (law d)) :=
  MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow B AllMarks.Label (Grid d)).symm
    (Layers.join_law ν AllMarks.source (Grid d))

theorem forget (ν : Measure B) [IsProbabilityMeasure ν] (d : ℕ) :
    MeasurePreserving (fun w : Input d B => Prod.fst ∘ w) (iid (source ν) (Grid d)) (iid ν (Grid d)) :=
  (show MeasurePreserving Prod.fst ((iid ν (Grid d)).prod (law d)) (iid ν (Grid d)) from
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩).comp (split ν d)

theorem fresh (ν : Measure B) [IsProbabilityMeasure ν] (d : ℕ) :
    MeasurePreserving (fun w : Input d B => Prod.snd ∘ w) (iid (source ν) (Grid d)) (law d) :=
  (show MeasurePreserving Prod.snd ((iid ν (Grid d)).prod (law d)) (law d) from
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩).comp (split ν d)

theorem output_exact (ho : ∀ᵐ u ∂iid ν (Grid d), ∀ x c, x ∈ cell u c ↔ owner u x = c)
    (hf : ∀ᵐ u ∂iid ν (Grid d), ∀ c, (cell u c).Nonempty → Feasible (cell u c).card (total u c)) :
    ∀ᵐ w ∂iid (source ν) (Grid d), ∀ c, (cell (Prod.fst ∘ w) c).Nonempty →
      (∑ x ∈ cell (Prod.fst ∘ w) c, realBit (output owner cell total x) w) = total (Prod.fst ∘ w) c := by
  filter_upwards [(forget ν d).quasiMeasurePreserving.ae ho,(forget ν d).quasiMeasurePreserving.ae hf,
    (fresh ν d).quasiMeasurePreserving.ae (exact_counts d)] with w hw hg he
  intro c hc
  refine Eq.trans ?_ (he c _ _ (hg c hc))
  apply sum_congr rfl
  intro x hx
  have hh : owner (Prod.fst ∘ w) x = c := (hw x c).mp hx
  simp only [realBit,output,hh,value]

theorem radius_tail (ν : Measure B) [IsProbabilityMeasure ν] (hr : Measurable r) (s : ℝ) :
    (iid (source ν) (Grid d)).real {w | s < (r (Prod.fst ∘ w) : ℝ)} =
      (iid ν (Grid d)).real {u | s < (r u : ℝ)} :=
  (forget ν d).measureReal_preimage (s:={u | s < (r u : ℝ)})
    (measurableSet_lt measurable_const ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hr)).nullMeasurableSet

theorem certificate (hl : ∀ᵐ u ∂iid ν (Grid d), owner u 0 ∈ box d (r u) ∧
    ∀ v, (∀ i ∈ box d (r u), u i = v i) → r u = r v ∧ owner u 0 = owner v 0 ∧
      cell u (owner u 0) = cell v (owner u 0) ∧ total u (owner u 0) = total v (owner u 0)) :
    ∀ᵐ w ∂iid (source ν) (Grid d), ∀ w', (∀ i ∈ box d (r (Prod.fst ∘ w)), w i = w' i) →
      r (Prod.fst ∘ w) = r (Prod.fst ∘ w') ∧ output owner cell total 0 w = output owner cell total 0 w' := by
  filter_upwards [(forget ν d).quasiMeasurePreserving.ae hl] with w hw
  intro w' he
  exact ⟨(hw.2 (Prod.fst ∘ w') fun i hi => congrArg Prod.fst (he i hi)).1,
    output_window 0 w w' _ hw.1 (fun u h => (hw.2 u h).2) he⟩

theorem readable (ho : ∀ x, Measurable (fun u => owner u x))
    (ha : ∀ c, Measurable (fun u => cell u c)) (hm : ∀ c, Measurable (fun u => total u c))
    (hl : ∀ᵐ u ∂iid ν (Grid d), owner u 0 ∈ box d (r u) ∧
      ∀ v, (∀ i ∈ box d (r u), u i = v i) → r u = r v ∧ owner u 0 = owner v 0 ∧
        cell u (owner u 0) = cell v (owner u 0) ∧ total u (owner u 0) = total v (owner u 0)) :
    Readable (iid (source ν) (Grid d)) (output owner cell total 0) := by
  refine ⟨fun b => output_meas ho ha hm 0 (measurableSet_singleton b),?_⟩
  filter_upwards [certificate hl] with w hw
  exact ⟨box d (r (Prod.fst ∘ w)),fun w' h => (hw w' h).2⟩

#print axioms ranks_independent
#print axioms split
#print axioms forget
#print axioms fresh
#print axioms output_exact
#print axioms radius_tail
#print axioms certificate
#print axioms readable
end Paper1Tail.PlanarFill
end
