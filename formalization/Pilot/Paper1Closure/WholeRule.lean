import Pilot.Paper1Closure.RankFill
import Pilot.Paper1Closure.CellRead

/-! A single Boolean rule for a whole cell. The offsets from the chosen
center identify each cell with a finite set, independently of the root. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
open Paper1.Closure.Voronoi Paper1.Closure.Tiling
open scoped Classical
noncomputable section
namespace Paper1.Closure.JoinedInput
variable {d : ℕ}
local instance wholeRuleValueSpace (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance wholeRuleValueSingle (N : ℕ) : MeasurableSingletonClass (Finset (Fin N)) := AllMarks.valueSingle N

theorem read_owner (r : ℕ) (x : Grid d) : Readable (tapeLaw d) (fun w => cellOwner r w x) := by
  refine ⟨fun _ => measurableSet_eq_fun (cell_meas r x) measurable_const,?_⟩
  filter_upwards [cell_local d r] with w hw
  exact (hw x).2

theorem read_region (r : ℕ) (c : Grid d) : Readable (tapeLaw d) (fun w => region r w c) := by
  refine ⟨fun A => ?_,region_local r c⟩
  have hm := region_meas r c (fun B => if B = A then (1:ℝ) else 0)
  simpa [Set.preimage] using hm (measurableSet_singleton (1:ℝ))

def pick (φ : ℝ) (r : ℕ) (x : Grid d) (w : Grid d → Label) :=
  let t := fun z => (w z).1.1
  let c := cellOwner r t x
  fillAt φ c (region r t c) x w

theorem pick_read (hd : 2 ≤ d) (φ : ℝ) (r : ℕ) (x : Grid d) :
    Readable (iid law (Grid d)) (pick φ r x) := by
  have hr := OldGroups.pull (base_projection d) (OldGroups.pull (priority_projection d) (read_owner r x))
  refine hr.bind (fun c w => fillAt φ c (region r (fun z => (w z).1.1) c) x w) ?_
  intro c
  have hs := OldGroups.pull (base_projection d) (OldGroups.pull (priority_projection d) (read_region r c))
  exact hs.bind (fun A => fillAt φ c A x) (fun A => fillAt_read hd φ c A x)

#print axioms read_owner
#print axioms read_region
#print axioms pick
#print axioms pick_read
end Paper1.Closure.JoinedInput
end
