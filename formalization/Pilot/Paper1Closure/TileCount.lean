import Pilot.Paper1Full.Conservation
import Pilot.Paper1Closure.TicketMoments
import Pilot.Paper1Closure.FullBoundary
import Pilot.Paper1Closure.BoxTiling

/-! The count of an actual translated cube is a measurable function of a
shift of the same iid field. Its unconditional law has finite support. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.OldGroups
open Paper1Full.Conservation (shift)
open Paper1.Closure.Flow Paper1.Closure.Tiling
noncomputable section
namespace Paper1.Closure.FlowInput
variable {d n : ℕ} {φ : ℝ}
local instance : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob

def cubeIndex (φ : ℝ) (n : ℕ) (w : Grid d → Mark) : Fin (n^d+1) :=
  Fin.cast (congrArg Nat.succ (box_sites_card d n)) (ticket φ (boxSites d n) w)

theorem cubeIndex_meas (hd : 2 ≤ d) (φ : ℝ) (n : ℕ) : Measurable (cubeIndex (d:=d) φ n) := by
  exact (measurable_of_finite (Fin.cast (congrArg Nat.succ (box_sites_card d n)))).comp
    (measurable_to_countable' (ticket_read hd φ (boxSites d n)).1)

theorem cubeIndex_read (hd : 2 ≤ d) (φ : ℝ) (n : ℕ) :
    Readable (iid site (Grid d)) (cubeIndex φ n) := by
  refine ⟨fun b => cubeIndex_meas hd φ n (measurableSet_singleton b),?_⟩
  filter_upwards [(ticket_read hd φ (boxSites d n)).2] with w hw
  obtain ⟨s,hs⟩ := hw
  exact ⟨s,fun w' h => congrArg (Fin.cast (congrArg Nat.succ (box_sites_card d n))) (hs w' h)⟩

theorem cubeIndex_shift (φ : ℝ) (n : ℕ) (b : Grid d) (w : Grid d → Mark) :
    (cubeIndex φ n (shift b w)).val = (ticket φ (tile n b) w).val := by
  change min ⌊actual φ (boxSites d n) (shift b w)⌋₊ (boxSites d n).card =
    min ⌊actual φ (tile n b) w⌋₊ (tile n b).card
  rw [actual_shift,box_sites_card,tile_card]
  rfl

def cubeLaw (φ : ℝ) (d n : ℕ) (k : Fin (n^d+1)) :=
  (iid site (Grid d)).real {w | cubeIndex φ n w = k}

theorem cube_expect (hd : 2 ≤ d) (φ : ℝ) (n : ℕ) (g : Fin (n^d+1) → ℝ) :
    Integrable (fun w => g (cubeIndex φ n w)) (iid site (Grid d)) ∧
    (∫ w, g (cubeIndex φ n w) ∂iid site (Grid d)) = weighted (cubeLaw φ d n) g := by
  let E (k : Fin (n^d+1)) := {w : Grid d → Mark | cubeIndex φ n w = k}
  have hm (k) : MeasurableSet (E k) := cubeIndex_meas hd φ n (measurableSet_singleton k)
  let f (k : Fin (n^d+1)) := (E k).indicator (fun _ => g k)
  have hi (k) : Integrable (f k) (iid site (Grid d)) := (integrable_const _).indicator (hm k)
  have he : (fun w : Grid d → Mark => g (cubeIndex φ n w)) = (fun w => ∑ k, f k w) := by
    funext w
    simp only [f,E,Set.indicator,Set.mem_setOf_eq]
    rw [sum_eq_single_of_mem (cubeIndex φ n w) (mem_univ _)]
    · exact (if_pos rfl).symm
    · exact fun _ _ h => if_neg (Ne.symm h)
  rw [he]
  refine ⟨integrable_finset_sum _ (fun k _ => hi k),?_⟩
  rw [integral_finset_sum _ (fun k _ => hi k)]
  refine sum_congr rfl fun k _ => ?_
  unfold f
  rw [integral_indicator (hm k),setIntegral_const,smul_eq_mul]
  rfl

theorem cube_translate (hd : 2 ≤ d) (φ : ℝ) (n : ℕ) (b : Grid d) (g : Fin (n^d+1) → ℝ) :
    (∫ w, g (cubeIndex φ n (shift b w)) ∂iid site (Grid d)) = weighted (cubeLaw φ d n) g := by
  have hs : MeasurePreserving (shift b) (iid site (Grid d)) (iid site (Grid d)) :=
    ⟨Paper1Full.Conservation.shift_meas _,Paper1Full.Conservation.injective_law site _ (fun _ _ h => add_left_cancel h)⟩
  have hm : Measurable (fun w : Grid d → Mark => g (cubeIndex φ n w)) :=
    (measurable_of_finite g).comp (cubeIndex_meas hd φ n)
  have he := integral_map (μ := iid site (Grid d)) hs.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hs.map_eq] at he
  exact he.symm.trans (cube_expect hd φ n g).2

#print axioms cubeIndex
#print axioms cubeIndex_meas
#print axioms cubeIndex_read
#print axioms cubeIndex_shift
#print axioms cubeLaw
#print axioms cube_expect
#print axioms cube_translate
end Paper1.Closure.FlowInput
end
