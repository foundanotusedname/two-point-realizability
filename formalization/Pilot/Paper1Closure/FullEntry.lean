import Pilot.Paper1Closure.CenterCorrection
import Pilot.Paper1Closure.RefinedMean

/-! Actual two-site integral inside one retained box under the iid site
law. The shifted whole-box count depends on its lower corner. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1Full.Conservation (shift)
open Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.FlowInput
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n : ℕ} {φ α : ℝ} {x y c : Grid d} {A : Finset (Grid d)}
local instance fullEntryValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance fullEntrySiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance fullEntrySiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
local instance fullEntryUniformProb : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob
variable (μ : Measure (Field d)) [IsProbabilityMeasure μ] [NeZero n]
set_option maxHeartbeats 2400000

theorem raw_layer (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (hn : 8/min φ (1-φ) ≤ (n:ℝ))
    (b : Grid d) (i j : Site d n) :
    (∫ a, ((∫ U, rawEntry μ i j (cubeIndex φ n (shift b (Layers.join (a,U))))
      ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2) ∂Arrow.law d) =
        correctedMoment (n:=n) μ (cubeLaw φ d n) φ i j := by
  let F (p : Grid d → Mark) := rawEntry μ i j (cubeIndex φ n p)
  have hm : Measurable F := (measurable_of_finite (rawEntry μ i j)).comp (cubeIndex_meas hd φ n)
  have hs : MeasurePreserving (shift b) (iid site (Grid d)) (iid site (Grid d)) :=
    ⟨Paper1Full.Conservation.shift_meas _,Paper1Full.Conservation.injective_law site _ (fun _ _ h => add_left_cancel h)⟩
  have hi : Integrable F (iid site (Grid d)) := (cube_expect hd φ n (rawEntry μ i j)).1
  have hi' := (hs.integrable_comp hm.aestronglyMeasurable).mpr hi
  rw [← integral_raw_entry μ hd hp hq hn b i j]
  exact (JoinedInput.layers_sub Greedy.fair Paper1Phase.FluxReal.uniform (F ∘ shift b)
    (hm.comp hs.measurable) hi' (φ^2)).symm

theorem full_pair (hd : 2 ≤ d) (hp : 0 < φ) (hq : φ < 1) (hscale : 8/min φ (1-φ) ≤ (n:ℝ))
    (hn : 0 < n) (h : corner n c x ∈ kept α n c A)
    (hy : y ∈ tile n (corner n c x)) (w : Tape d) :
    (∫ a, ((∫ U, ∫ m, ∫ e, realBit (sample φ α hn c A x) (pack w (Layers.join (a,U)) m e) *
      realBit (sample φ α hn c A y) (pack w (Layers.join (a,U)) m e)
      ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)
      ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2) ∂Arrow.law d) =
        correctedMoment (n:=n) μ (cubeLaw φ d n) φ (relative hn c x) (relative hn c y) := by
  have hb : corner n c y = corner n c x := corner_const hy
  have h' : corner n c y ∈ kept α n c A := by rw [hb];exact h
  rw [← raw_layer μ hd hp hq hscale (corner n c x) (relative hn c x) (relative hn c y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  refine congrArg (fun z : ℝ => z - φ^2) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp_rw [box_value hn h φ,box_value hn h' φ,hb]
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  exact Marks.selected_pair (law_all_counts μ n) (corner n c x)
    (cubeIndex φ n (shift (corner n c x) (Layers.join (a,U)))) (relative hn c x) (relative hn c y)

#print axioms raw_layer
#print axioms full_pair
end Paper1.Closure.Refined
end
