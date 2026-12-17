import Pilot.Paper1Tail.PlanarLatticeBounds
import Pilot.Paper1Tail.PlanarBridgeFiber

/-! The candidate graph lives on the same product of voting and position
marks as the continuum integration formula. Each cell contains exactly
its own four representatives, almost surely, simultaneously for all cells. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2000000
variable {B : ℝ} {r : Priorities} (hr : regular B r) (hB : 100 ≤ B)

def sceneLaw := (poolLaw Site).prod (locations (cell B r) (cell_pos hr hB))

def legitimate (z : Scene B r) := (∀ i, z.1 i ∈ Set.Ico (0:ℝ) 1) ∧
  completed B r z.1 ∧ (∀ n : Node B r, z.2 n ∈ cell B r n.2)

theorem legitimate_ae : ∀ᵐ z ∂sceneLaw hr hB, legitimate z := by
  unfold sceneLaw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (pool_interval (P:=Site)),
    Measure.quasiMeasurePreserving_fst.ae (completed_ae hr hB),
    Measure.quasiMeasurePreserving_snd.ae (locations_mem (cell B r) (cell_pos hr hB) (cell_meas hB))]
    with z hu hc hm
  exact ⟨hu,hc,fun n => hm n.1 n.2⟩

theorem representative_iff {z : Scene B r} (hz : legitimate z) (q : Bottom B r) (n : Node B r) :
    z.2 n ∈ cell B r q ↔ n ∈ Bridge.fiber q := by
  rw [Bridge.fiber_mem]
  constructor
  · intro hin
    by_contra hne
    exact Set.disjoint_left.mp (cells_disjoint B r hne) (hz.2.2 n) hin
  · rintro rfl
    exact hz.2.2 n

#print axioms legitimate_ae
#print axioms representative_iff
end Paper1Tail.Planar.Lattice
end
