import Pilot.Paper1Tail.PlanarLatticeData
import Pilot.Paper1Tail.PlanarLatticeScene
import Pilot.Paper1Tail.PlanarBridgeSites

/-! Push the global iid arrays to the marked graph of a fixed mesh. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
variable {B J ε : ℝ} {r : Priorities} {w : Marks}

abbrev marksLaw := (poolLaw Site).prod cloudLaw

def scene (B : ℝ) (r : Priorities) (w : Marks) : Scene B r := (w.1,positions B r w.2)

theorem scene_law (hr : regular B r) (hB : 100 ≤ B) :
    MeasurePreserving (scene B r) marksLaw (sceneLaw hr hB) :=
  (MeasurePreserving.id (poolLaw Site)).prod (positions_law hB hr)

theorem scene_ae (hr : regular B r) (hB : 100 ≤ B) :
    ∀ᵐ w ∂marksLaw, legitimate (scene B r w) :=
  (scene_law hr hB).quasiMeasurePreserving.ae (legitimate_ae hr hB)

theorem X_raw (B : ℝ) (r : Priorities) (w : Marks) (n : Node B r) :
    X B r w (raw B r n) = (scene B r w).2 n := rfl

theorem predecessor_bottom (hc : completed B r w.1) {n m : Post} (hm : m ∈ P B J r w n) :
    mesh point B r 1 m.2 := by
  have he := layered B J r w hc n m hm
  rw [P,← he] at hm
  exact ((incoming_iff hc n m).mp hm).2.1

theorem field_eq (a : Site) : Field.fiber a = Bridge.fiber a := by
  ext n
  rw [Field.fiber_mem,Bridge.fiber_mem]

theorem weight_sum (hc : completed B r w.1) (n : Node B r) :
    (∑ p ∈ T B J r w (raw B r n), W B J ε r w (raw B r n) p) =
      ∑ p ∈ choices B J r (scene B r w) n, values B J r (scene B r w) ε n p := by
  refine sum_congr rfl fun p hp => ?_
  exact Bridge.siteValue_eq (z:=scene B r w) (J:=J) (n:=n) ε hc (X_raw B r w) hp

#print axioms scene_law
#print axioms scene_ae
#print axioms X_raw
#print axioms predecessor_bottom
#print axioms field_eq
#print axioms weight_sum
end Paper1Tail.Planar.Lattice.Algorithm
end
