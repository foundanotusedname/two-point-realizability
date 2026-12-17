import Pilot.Paper1Tail.PlanarBridgeSites
import Pilot.Paper1Tail.PlanarBridgeCells

/-! Actual lattice counts under the pair of iid uniform fields. The
realized locations are only inspected at certified bottom centers. -/
open MeasureTheory Finset Paper1Tail.Kernel Paper1Tail.Planar.Lattice
open Paper1Tail.PlanarFill (CountMarks countLaw)
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Bridge
set_option maxHeartbeats 2400000
variable (B J ε : ℝ) (r : Priorities)

def siteCount (u : Pool Site) (Y : Post → Plane) (k : ℕ) (d : Triple) (Λ : ℝ)
    (b : Post → ℝ) (a : Site) (m : CountMarks Post) :=
  raw k d Λ (siteLevel B r u) (siteParents B J r u) (siteArrow Y) b (siteTable B J r u)
    (siteValue B J ε r u Y) (fiber a) m.1 m.2

variable {B r} {z : Scene B r} {Y : Post → Plane}

theorem site_moment (k : ℕ) (d : Triple) (Λ : ℝ) (b : Post → ℝ)
    (a c : Bottom B r) (x y : ℝ) (ha : ∀ j, b (j,a.val) = x / 4) (hc : ∀ j, b (j,c.val) = y / 4)
    (hz : completed B r z.1) (hY : ∀ n, Y (Lattice.raw B r n) = z.2 n)
    (hw : ∀ n, 0 < ∑ p ∈ choices B J r z n, values B J r z ε n p) :
    (∫ m, (siteCount B J ε r z.1 Y k d Λ b a.val m - x) *
      (siteCount B J ε r z.1 Y k d Λ b c.val m - y) ∂countLaw Post) =
    moment (grade B r z) (parents B J r z) (choices B J r z) (values B J r z ε) (target B r)
      (fiber a) (fiber c) k (fun n => b (Lattice.raw B r n)) d Λ z.2 := by
  exact fiber_moment (centerMap B r) k d Λ (grade B r z) (parents B J r z)
    (fun n => b (Lattice.raw B r n)) (choices B J r z) (values B J r z ε) (target B r) z.2
    (siteLevel B r z.1) (siteParents B J r z.1) (siteArrow Y) b (siteTable B J r z.1)
    (siteValue B J ε r z.1 Y) a c x y ha hc (graph_layered hz J)
    (fun n _ => siteParents_map hz J n) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ hp => siteValue_eq ε hz hY hp)
    (fun i _ _ _ _ hp _ => siteArrow_eq hz hY hp i) (fun i _ => hw i)

#print axioms siteCount
#print axioms site_moment
end Paper1Tail.Planar.Bridge
end
