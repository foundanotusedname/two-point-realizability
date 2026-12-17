import Pilot.Paper1Closure.IndependentMarks
import Pilot.Paper1Closure.SamplingNoise

/-! One collection of independent site labels works for every size and
count of the random Voronoi pieces. -/
open MeasureTheory ProbabilityTheory Finset Paper1Full.Resampling Paper1.Boxes
open scoped Classical
noncomputable section
namespace Paper1.Closure.AllMarks
variable {I : Type}

abbrev Index := Σ N : ℕ, Fin (N+1)
abbrev Value (j : Index) := Finset (Fin j.1)
abbrev Label := (j : Index) → Value j

local instance valueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤
local instance valueSingle (N : ℕ) : MeasurableSingletonClass (Finset (Fin N)) :=
  ⟨fun _ => trivial⟩

theorem legal (j : Index) : Legal j.2.val ((j.2.val:ℝ)/j.1)
    (Paper1.Boxes.uniform j.2.val : Value j → ℝ) := by
  have h : j.2.val ≤ Fintype.card (Fin j.1) := by rw [Fintype.card_fin];exact Nat.le_of_lt_succ j.2.isLt
  simpa using selection_legal h

abbrev marginal (j : Index) : Measure (Value j) := RandomFilling.law (legal j)

def source : Measure Label := Measure.infinitePi marginal

instance source_prob : IsProbabilityMeasure source := by unfold source;infer_instance

theorem coordinate (j : Index) : (source.map fun w => w j) = marginal j := by
  ext s hs
  let t : (i : Index) → Set (Value i) := fun i => if h : i = j then h.symm ▸ s else Set.univ
  have he : t j = s := by simp [t]
  have hm (i : Index) (hi : i ∈ ({j} : Finset Index)) : MeasurableSet (t i) := by
    obtain rfl := mem_singleton.mp hi
    rwa [he]
  rw [Measure.map_apply (measurable_pi_apply j) hs]
  have h := Measure.infinitePi_pi marginal (s:={j}) (t:=t) hm
  simpa [Set.pi,Set.preimage,he,source] using h

theorem expected (x : I) (j : Index) (f : Value j → ℝ) :
    (∫ w, f (w x j) ∂iid source I) = avg (Paper1.Boxes.uniform j.2.val) f := by
  have hm : Measurable (fun w : I → Label => w x j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply x)
  have he : (iid source I).map (fun w => w x j) = marginal j := by
    change (iid source I).map ((fun m : Label => m j) ∘ (fun w => w x)) = _
    rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply x),eval_law,coordinate]
  have h := integral_map (μ:=iid source I) hm.aemeasurable (measurable_of_finite f).aestronglyMeasurable
  rw [he,marginal,RandomFilling.law_expect] at h
  exact h.symm

theorem mean (x : I) (j : Index) (i : Fin j.1) :
    (∫ w, occ i (w x j) ∂iid source I) = (j.2.val:ℝ)/j.1 :=
  (expected x j (occ i)).trans ((legal j).2.2.2 i)

theorem same (x : I) (j : Index) (i l : Fin j.1) :
    (∫ w, occ i (w x j)*occ l (w x j) ∂iid source I) =
      avg (Paper1.Boxes.uniform j.2.val) (fun X => occ i X * occ l X) :=
  expected x j (fun X => occ i X * occ l X)

theorem distinct {x y : I} (hne : x ≠ y) (j k : Index) (i : Fin j.1) (l : Fin k.1) :
    (∫ w, occ i (w x j)*occ l (w y k) ∂iid source I) =
      ((j.2.val:ℝ)/j.1)*((k.2.val:ℝ)/k.1) := by
  have h := (independent_labels source I).indepFun hne
  have fm : Measurable (fun a : Label => occ i (a j)) :=
    (measurable_of_finite (occ i)).comp (measurable_pi_apply j)
  have gm : Measurable (fun a : Label => occ l (a k)) :=
    (measurable_of_finite (occ l)).comp (measurable_pi_apply k)
  have h1 : Measurable (fun w : I → Label => occ i (w x j)) := fm.comp (measurable_pi_apply x)
  have h2 : Measurable (fun w : I → Label => occ l (w y k)) := gm.comp (measurable_pi_apply y)
  have hm : Measurable (fun p : ℝ × ℝ => p.1*p.2) := measurable_fst.mul measurable_snd
  have he := integral_map (μ:=iid source I) (h1.prodMk h2).aemeasurable hm.aestronglyMeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).mp (h.comp fm gm)
  rw [hmap,integral_prod_mul (fun z : ℝ => z) (fun z : ℝ => z),
    integral_map h1.aemeasurable (show Measurable (fun z : ℝ => z) from measurable_id).aestronglyMeasurable,
    integral_map h2.aemeasurable (show Measurable (fun z : ℝ => z) from measurable_id).aestronglyMeasurable] at he
  exact he.symm.trans (congrArg₂ (· * ·) (mean x j i) (mean y k l))

#print axioms Index
#print axioms Value
#print axioms Label
#print axioms legal
#print axioms marginal
#print axioms source
#print axioms source_prob
#print axioms coordinate
#print axioms expected
#print axioms mean
#print axioms same
#print axioms distinct
end Paper1.Closure.AllMarks
end
