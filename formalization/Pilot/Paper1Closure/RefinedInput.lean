import Pilot.Paper1Closure.TileGeometry
import Pilot.Paper1Closure.TileCount
import Pilot.Paper1Closure.RealBoxLaw
import Pilot.Paper1Closure.WholeShift

/-! A single iid source for both kinds of refined pieces. Full boxes read a
corrected marginal at their lower corner. All other sites use the uniform
subset of the remainder indexed by the greedy center. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1Full.Conservation (shift)
open Paper1.Closure.Voronoi Paper1.Closure.Tiling
open scoped Classical
noncomputable section
namespace Paper1.Closure.Refined
variable {d n : ℕ}
local instance refinedInputValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance refinedInputSiteSpace (d n : ℕ) : MeasurableSpace (Finset (Site d n)) := ⊤
local instance refinedInputSiteSingle (d n : ℕ) : MeasurableSingletonClass (Finset (Site d n)) := ⟨fun _ => trivial⟩

abbrev Extra (d n : ℕ) := Fin (n^d+1) → Finset (Site d n)
abbrev Label (d n : ℕ) := JoinedInput.Label × Extra d n

variable (μ : Measure (Field d)) [IsProbabilityMeasure μ]

def source (n : ℕ) [NeZero n] : Measure (Label d n) :=
  JoinedInput.law.prod (Marks.source (law_all_counts μ n))

variable [NeZero n]

instance source_prob : IsProbabilityMeasure (source μ n) := by unfold source; infer_instance

theorem fst_projection : MeasurePreserving (fun w => Prod.fst ∘ w)
    (iid (source μ n) (Grid d)) (iid JoinedInput.law (Grid d)) := by
  apply OldGroups.iid_push (g:=Prod.fst) (ν:=JoinedInput.law)
  exact ⟨measurable_fst,by rw [source,Measure.map_fst_prod,measure_univ,one_smul]⟩

def count (φ : ℝ) (n : ℕ) (b : Grid d) (w : Grid d → Label d n) : Fin (n^d+1) :=
  FlowInput.cubeIndex φ n (shift b (fun z => (w z).1.1.2))

theorem count_read (hd : 2 ≤ d) (φ : ℝ) (b : Grid d) :
    Readable (iid (source μ n) (Grid d)) (count φ n b) := by
  have hr := OldGroups.pull (fst_projection (n:=n) μ)
    (OldGroups.pull (JoinedInput.base_projection d) (JoinedInput.base_count hd φ (tile n b)))
  have he : count φ n b = fun w : Grid d → Label d n =>
      Fin.cast (congrArg Nat.succ (tile_card n b)) (FlowInput.ticket φ (tile n b) (fun z => (w z).1.1.2)) := by
    funext w
    exact Fin.ext (FlowInput.cubeIndex_shift φ n b (fun z => (w z).1.1.2))
  rw [he]
  exact hr.map (Fin.cast (congrArg Nat.succ (tile_card n b)))

def atBox (b : Grid d) (i : Site d n) (k : Fin (n^d+1)) (w : Grid d → Label d n) :=
  decide (i ∈ (w b).2 k)

theorem atBox_read (b : Grid d) (i : Site d n) (k : Fin (n^d+1)) :
    Readable (iid (source μ n) (Grid d)) (atBox b i k) := by
  have hm : Measurable (atBox b i k) :=
    (measurable_of_finite (fun X : Finset (Site d n) => decide (i ∈ X))).comp
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply b)))
  refine ⟨fun b => hm (measurableSet_singleton b),?_⟩
  refine Filter.Eventually.of_forall fun w => ⟨{b},fun w' h => ?_⟩
  simp only [atBox,h b (mem_singleton_self _)]

def sample (φ α : ℝ) (hn : 0 < n) (c : Grid d) (A : Finset (Grid d)) (x : Grid d)
    (w : Grid d → Label d n) :=
  let b := corner n c x
  if b ∈ kept α n c A then atBox b (relative hn c x) (count φ n b w) w
  else JoinedInput.fillAt φ c (leftover α n c A) x (Prod.fst ∘ w)

theorem sample_read (hd : 2 ≤ d) (φ α : ℝ) (hn : 0 < n) (c : Grid d)
    (A : Finset (Grid d)) (x : Grid d) :
    Readable (iid (source μ n) (Grid d)) (sample φ α hn c A x) := by
  by_cases h : corner n c x ∈ kept α n c A
  · have he : sample φ α hn c A x = fun w =>
        atBox (corner n c x) (relative hn c x) (count φ n (corner n c x) w) w := by
      funext w
      simp only [sample,if_pos h]
    rw [he]
    exact (count_read (n:=n) μ hd φ (corner n c x)).bind
      (atBox _ (relative hn c x)) (atBox_read μ _ _)
  · have he : sample φ α hn c A x = fun w =>
        JoinedInput.fillAt φ c (leftover α n c A) x (Prod.fst ∘ w) := by
      funext w
      simp only [sample,if_neg h]
    rw [he]
    exact OldGroups.pull (fst_projection μ) (JoinedInput.fillAt_read hd φ c _ x)

def output (φ α : ℝ) (hn : 0 < n) (r : ℕ) (x : Grid d) (w : Grid d → Label d n) :=
  let t := fun z => (w z).1.1.1
  let c := cellOwner r t x
  sample φ α hn c (region r t c) x w

theorem output_read (hd : 2 ≤ d) (φ α : ℝ) (hn : 0 < n) (r : ℕ) (x : Grid d) :
    Readable (iid (source μ n) (Grid d)) (output φ α hn r x) := by
  have ht := OldGroups.pull (fst_projection (n:=n) μ) (OldGroups.pull (JoinedInput.base_projection d)
    (OldGroups.pull (JoinedInput.priority_projection d) (JoinedInput.read_owner r x)))
  refine ht.bind (fun c w => sample φ α hn c (region r (fun z => (w z).1.1.1) c) x w) ?_
  intro c
  have hr := OldGroups.pull (fst_projection (n:=n) μ) (OldGroups.pull (JoinedInput.base_projection d)
    (OldGroups.pull (JoinedInput.priority_projection d) (JoinedInput.read_region r c)))
  exact hr.bind (fun A => sample φ α hn c A x) (fun A => sample_read μ hd φ α hn c A x)

#print axioms source
#print axioms source_prob
#print axioms fst_projection
#print axioms count
#print axioms count_read
#print axioms atBox
#print axioms atBox_read
#print axioms sample
#print axioms sample_read
#print axioms output
#print axioms output_read
end Paper1.Closure.Refined
end
