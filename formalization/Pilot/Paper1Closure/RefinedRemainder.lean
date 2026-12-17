import Pilot.Paper1Closure.FillMoments
import Pilot.Paper1Closure.RefinedMean

/-! A pair of sites in the same remainder reads exactly the uniform
subset of that remainder, even if some entire boxes were moved into it.
The independent field of corrected box labels integrates out completely. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1.Closure.Voronoi Paper1.Closure.Tiling Paper1.Closure.Flow
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n r : ℕ} {φ α : ℝ} {x y c : Grid d} {A : Finset (Grid d)}
local instance refinedRemainderValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance refinedRemainderSiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance refinedRemainderSiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
local instance refinedRemainderUniformProb : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob
variable (μ : Measure (Field d)) [IsProbabilityMeasure μ] [NeZero n]
set_option maxHeartbeats 2400000

theorem remainder_pair (hd : 2 ≤ d) (hn : 0 < n) (hx : x ∈ leftover α n c A)
    (hy : y ∈ leftover α n c A) (ha : FlowInput.feasible φ (leftover α n c A)) (w : Tape d) :
    ∀ᵐ a ∂Arrow.law d,
      (∫ U, ∫ m, ∫ e, realBit (sample φ α hn c A x) (pack w (Layers.join (a,U)) m e) *
        realBit (sample φ α hn c A y) (pack w (Layers.join (a,U)) m e)
        ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)
        ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
          inside (OldGroups.axis d 0) (OldGroups.axis d 1) φ (leftover α n c A) x y := by
  have hx' := (in_leftover hn (leftover_sub α n c A hx)).mp hx
  have hy' := (in_leftover hn (leftover_sub α n c A hy)).mp hy
  filter_upwards [JoinedInput.fill_same hd c hx hy ha w] with a h
  refine Eq.trans ?_ h
  refine congrArg (fun z : ℝ => z - φ^2) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  let f (z : Grid d) := realBit (JoinedInput.fillAt φ c (leftover α n c A) z)
    (JoinedInput.combine w a U m)
  have he (e : Grid d → Extra d n) : realBit (sample φ α hn c A x) (pack w (Layers.join (a,U)) m e) *
      realBit (sample φ α hn c A y) (pack w (Layers.join (a,U)) m e) = f x * f y := by
    simp only [realBit,sample,if_neg hx',if_neg hy']
    rfl
  simp only [he,integral_const,measureReal_univ_eq_one,one_smul]
  rfl

theorem same_remainder (hd : 2 ≤ d) (hn : 0 < n) (w : Tape d)
    (hw : ∀ q, (available r w q).Nonempty) (hspill : inSpill α n r w)
    (hc : FlowInput.feasible φ (piece α n r w 0)) (y : Grid d) (hy : y ∈ piece α n r w 0) :
    ∀ᵐ a ∂Arrow.law d,
      (∫ U, ∫ m, ∫ e, realBit (output φ α hn r 0) (pack w (Layers.join (a,U)) m e) *
        realBit (output φ α hn r y) (pack w (Layers.join (a,U)) m e)
        ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)
        ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - φ^2 =
          inside (OldGroups.axis d 0) (OldGroups.axis d 1) φ (piece α n r w 0) 0 y := by
  let b := cellOwner r w 0
  let D := region r w b
  have h0 : (0 : Grid d) ∈ leftover α n b D := hspill
  have he : piece α n r w 0 = leftover α n b D := by
    exact if_neg ((in_leftover hn (leftover_sub α n b D h0)).mp h0)
  rw [he] at hy hc ⊢
  have ho : cellOwner r w y = b := (in_region hw).mp (leftover_sub α n b D hy)
  simp only [output_bit,ho]
  exact remainder_pair μ hd hn h0 hy hc w

#print axioms remainder_pair
#print axioms same_remainder
end Paper1.Closure.Refined
end
