import Pilot.Paper2Full.RadialPartition
import Pilot.Paper2Full.RadialSequence
import Pilot.Paper2Full.WindowWeight
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The trial event in the actual Euclidean window. Ball inclusion in the
window is the geometric clearance required in the pressure argument. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1000000
variable {d n : ℕ} {D : Set ℝ} {b ε R : ℝ}

theorem trial_balls_disjoint (he : ε ≤ b/3) (hb : 0 < b)
    (hw : ∀ t ∈ D, b ≤ t) {c : Fin n → Space d}
    (hc : ∀ i j, i ≠ j → dist (c i) (c j) ∈ D) :
    Pairwise (fun i j => Disjoint (ball (c i) (ε/10)) (ball (c j) (ε/10))) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  have hx' := Metric.mem_ball.mp hx
  have hy' := Metric.mem_ball.mp hy
  rw [dist_comm x] at hx'
  linarith [dist_triangle (c i) x (c j),hw _ (hc i j hij)]

theorem ball_partition {s : Set (Space d)} (hs : volume s ≠ ∞)
    (he : 0 < ε) (heb : ε ≤ b/3) (hb : 0 < b) (hw : ∀ t ∈ D, b ≤ t)
    {c : Fin n → Space d} (hc : ∀ i j, i ≠ j → dist (c i) (c j) ∈ D)
    (hsub : ∀ i, ball (c i) (ε/10) ⊆ s) {v : Space d → ℝ}
    (hz : ∀ x, R+1 ≤ ‖x‖ ∨ infDist ‖x‖ D ≤ ε/3 → v x = 0) (z : ℝ≥0∞) :
    (z * volume (ball (0 : Space d) (ε/10)))^n ≤ partition (volume.restrict s) z (fun _ => 1)
      (interaction (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) := by
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hs⟩
  refine cell_partition (A:=fun i => ball (c i) (ε/10)) (fun _ => isOpen_ball.measurableSet)
    (trial_balls_disjoint heb hb hw hc) ?_ ?_ z
  · intro i
    rw [Measure.restrict_apply isOpen_ball.measurableSet,inter_eq_left.mpr (hsub i)]
    exact Measure.addHaar_ball_center _ _ _
  · intro i j hij x hx y hy
    have hv := perturbation_zero he.le hz (hc i j hij) (Metric.mem_ball.mp hx).le (Metric.mem_ball.mp hy).le
    simp [interaction,factor,hv]

#print axioms trial_balls_disjoint
#print axioms ball_partition
end Paper2.Selection
end
