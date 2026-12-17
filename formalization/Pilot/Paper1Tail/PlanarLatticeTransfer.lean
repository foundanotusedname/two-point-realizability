import Pilot.Paper1Tail.PlanarLatticeMarks
import Pilot.Paper1Tail.PlanarLatticeMoments
import Pilot.Paper1Tail.PlanarBridgeSiteMoment

/-! Push the two-site identity back to the common product law. The
position projection is generally many-to-one. Integrability of the
cell moment justifies the change of variables. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset Paper1Phase.FluxReal
open Paper1Tail.PlanarFill (countLaw)
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 490000
set_option synthInstance.maxHeartbeats 240000
variable {B J δ ε φ : ℝ} {r : Priorities} {w : Marks} {k : ℕ}

theorem total_site (B J ε φ Λ : ℝ) (r : Priorities) (w : Marks) (k : ℕ) (v : Aux) (a : Site) :
    total B J ε φ Λ r w k v a =
      Bridge.siteCount B J ε r w.1 (X B r w) k 0 Λ (baseLoad B φ r) a v := by
  rw [total,field_eq]
  rfl

variable (hr : regular B r) (hB : 100 ≤ B) (h : calibrated J δ ε k)
include hr hB h

theorem total_pair (φ : ℝ) (a b : Bottom B r) (hw : legitimate (scene B r w)) :
    (∫ v, (total B J ε φ (1/low J δ ε) r w k v a.val - φ*mass B r 0 a.val) *
      (total B J ε φ (1/low J δ ε) r w k v b.val - φ*mass B r 0 b.val) ∂countLaw Post) =
    cellMoment B J ε (1/low J δ ε) r k (fun n => baseLoad B φ r (raw B r n)) a b (scene B r w) := by
  simp only [total_site]
  exact Bridge.site_moment (z:=scene B r w) (Y:=X B r w) J ε k 0 (1/low J δ ε) (baseLoad B φ r)
    a b (φ*mass B r 0 a.val) (φ*mass B r 0 b.val) (fun _ => rfl) (fun _ => rfl) hw.2.1 (X_raw B r w) (valid_rows hr hB h hw).2.1

theorem pull_moment (φ : ℝ) (a b : Bottom B r) :
    (∫ w, cellMoment B J ε (1/low J δ ε) r k (fun n => baseLoad B φ r (raw B r n)) a b
      (scene B r w) ∂marksLaw) = 4*(1/low J δ ε)*H ε (J*B) (cell B r a) (cell B r b) := by
  obtain ⟨hi,hi'⟩ := cell_moment hr hB h (fun n => baseLoad B φ r (raw B r n)) a b
  have hp := scene_law hr hB
  rw [← hp.map_eq] at hi hi'
  rw [integral_map hp.measurable.aemeasurable hi.aestronglyMeasurable] at hi'
  exact hi'

#print axioms total_site
#print axioms total_pair
#print axioms pull_moment
end Paper1Tail.Planar.Lattice.Algorithm
end
