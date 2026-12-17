import Pilot.Paper1Closure.RefinedShift
import Pilot.Paper1Closure.JoinedAverage
import Pilot.Paper1Closure.TicketCross

/-! Under independent subset draws the actual output of every piece has
conditional mean equal to the realized ticket divided by its cardinality.
Both laws use the same flow input. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy Paper1.Boxes.Mixed
open Paper1Full.Conservation (shift)
open Paper1.Closure.Voronoi Paper1.Closure.Tiling
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n : ℕ} {φ α : ℝ} {x c : Grid d} {A : Finset (Grid d)}
local instance refinedMeanValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance refinedMeanSiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance refinedMeanSiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩
local instance refinedMeanUniformProb : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob
variable (μ : Measure (Field d)) [IsProbabilityMeasure μ]

def pack (w : Tape d) (p : Grid d → FlowInput.Mark) (m : Grid d → AllMarks.Label)
    (e : Grid d → Extra d n) : Grid d → Label d n := Layers.join (Layers.join (Layers.join (w,p),m),e)

theorem output_bit (φ α : ℝ) (hn : 0 < n) (r : ℕ) (x : Grid d) (w : Tape d)
    (p : Grid d → FlowInput.Mark) (m : Grid d → AllMarks.Label) (e : Grid d → Extra d n) :
    realBit (output φ α hn r x) (pack w p m e) =
      realBit (sample φ α hn (cellOwner r w x) (region r w (cellOwner r w x)) x) (pack w p m e) := by
  have ht : (fun z => (pack w p m e z).1.1.1) = w := rfl
  simp only [realBit,output,ht]

theorem box_value (hn : 0 < n) (h : corner n c x ∈ kept α n c A) (φ : ℝ)
    (w : Tape d) (p : Grid d → FlowInput.Mark) (m : Grid d → AllMarks.Label) (e : Grid d → Extra d n) :
    realBit (sample φ α hn c A x) (pack w p m e) =
    occ (relative hn c x) (e (corner n c x) (FlowInput.cubeIndex φ n (shift (corner n c x) p))) := by
  have hp : (fun z => (pack w p m e z).1.1.2) = p := rfl
  have he : (pack w p m e (corner n c x)).2 = e (corner n c x) := rfl
  simp only [realBit,sample,if_pos h,atBox,count,hp,he,decide_eq_true_eq,occ]

theorem rest_value (hn : 0 < n) (h : corner n c x ∉ kept α n c A) (hx : x ∈ A) (φ : ℝ)
    (w : Tape d) (p : Grid d → FlowInput.Mark) (m : Grid d → AllMarks.Label) (e : Grid d → Extra d n) :
    let R := leftover α n c A
    realBit (sample φ α hn c A x) (pack w p m e) =
    occ (JoinedInput.rank c R x ((in_leftover hn hx).mpr h)) (m c ⟨R.card,FlowInput.ticket φ R p⟩) := by
  intro R
  have hr : x ∈ leftover α n c A := (in_leftover hn hx).mpr h
  have hm : ((Prod.fst ∘ pack w p m e) c).2 = m c := rfl
  simp only [realBit,sample,if_neg h,JoinedInput.fillAt,JoinedInput.draw,dif_pos hr,hm,
    decide_eq_true_eq,occ,R]
  rfl

variable [NeZero n]

theorem patch_mean (hn : 0 < n) (hx : x ∈ A) (c : Grid d) (φ α : ℝ)
    (w : Tape d) (p : Grid d → FlowInput.Mark) :
    (∫ m, ∫ e, realBit (sample φ α hn c A x) (pack w p m e)
      ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)) =
      FlowInput.share φ (patch α n c A x) p := by
  by_cases h : corner n c x ∈ kept α n c A
  · rw [patch,if_pos h]
    simp_rw [box_value hn h φ,box_mark_mean μ,FlowInput.cubeIndex_shift]
    simp only [integral_const,measureReal_univ_eq_one,one_smul,FlowInput.share,tile_card,Nat.cast_pow]
  · rw [patch,if_neg h]
    simp_rw [rest_value hn h hx φ]
    simp only [integral_const,measureReal_univ_eq_one,one_smul,FlowInput.share]
    exact AllMarks.mean c ⟨(leftover α n c A).card,FlowInput.ticket φ (leftover α n c A) p⟩
      (JoinedInput.rank c _ x ((in_leftover hn hx).mpr h))

theorem site_mean (hn : 0 < n) (r : ℕ) (φ α : ℝ) (w : Tape d)
    (hw : ∀ q, (available r w q).Nonempty) (x : Grid d) (p : Grid d → FlowInput.Mark) :
    (∫ m, ∫ e, realBit (output φ α hn r x) (pack w p m e)
      ∂iid (Marks.source (law_all_counts μ n)) (Grid d) ∂iid AllMarks.source (Grid d)) =
      FlowInput.share φ (piece α n r w x) p := by
  simp only [output_bit]
  exact patch_mean μ hn ((in_region hw).mpr rfl) (cellOwner r w x) φ α w p

#print axioms pack
#print axioms output_bit
#print axioms box_value
#print axioms rest_value
#print axioms patch_mean
#print axioms site_mean
end Paper1.Closure.Refined
end
