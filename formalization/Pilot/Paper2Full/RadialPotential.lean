import Pilot.Paper2Full.RadialProfile
import Pilot.Paper3Full.PoissonLocal

/-! Positive temperature radial potentials with prescribed allowed distances.
The profile is constant in a genuine neighborhood of the origin. -/
open Set Metric Filter Paper3.PoissonMarked
open scoped ContDiff Topology
noncomputable section
namespace Paper2.Selection
variable {d : ℕ} {D : Set ℝ} {b ε R H : ℝ}

theorem smooth_potential (d : ℕ) (hne : D.Nonempty) (hb : 0 < b) (hw : ∀ t ∈ D, b ≤ t)
    (he : 0 < ε) (heb : ε ≤ b/3) (hr : b/3 ≤ R) (hh : 0 ≤ H) :
    ∃ v : Space d → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*H)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ R → ε ≤ infDist ‖x‖ D → v x = 10*H) ∧
      (∀ x, R+1 ≤ ‖x‖ ∨ infDist ‖x‖ D ≤ ε/3 → v x = 0) ∧
      (∀ x, ‖x‖ ≤ b/3 → v x = 10*H) := by
  obtain ⟨f,hf,hbnd,ho,hz,hnear⟩ := smooth_profile hne hb hw he heb hr hh
  refine ⟨fun x => f ‖x‖,?_,?_,fun x => hbnd ‖x‖,fun _ _ h => congrArg f h,
    fun x => ho ‖x‖,fun x => hz ‖x‖,fun x => hnear ‖x‖⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c:=(10*H:ℝ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Space d) (show 0 < b/3 by positivity)] with y hy
      exact hnear _ (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hy).le)
    · exact hf.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  · refine exists_compact_iff_hasCompactSupport.mp ⟨closedBall 0 (R+1), isCompact_closedBall _ _, ?_⟩
    intro x hx
    apply hz
    left
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact le_of_not_ge hx

/-- Independent perturbations in the balls of radius ε/10 have no pair energy. -/
theorem perturbation_zero {v : Space d → ℝ} (he : 0 ≤ ε)
    (hz : ∀ x, R+1 ≤ ‖x‖ ∨ infDist ‖x‖ D ≤ ε/3 → v x = 0)
    {a b x y : Space d} (hab : dist a b ∈ D) (hx : dist x a ≤ ε/10) (hy : dist y b ≤ ε/10) :
    v (x-y) = 0 := by
  apply hz
  right
  refine (infDist_le_dist_of_mem hab).trans ?_
  rw [Real.dist_eq,← dist_eq_norm,abs_le]
  have h1 := dist_triangle x a y
  have h2 := dist_triangle a b y
  have h3 := dist_triangle a x b
  have h4 := dist_triangle x y b
  rw [dist_comm b y] at h2
  rw [dist_comm a x] at h3
  constructor <;> linarith

#print axioms smooth_potential
#print axioms perturbation_zero
end Paper2.Selection
end
