import Pilot.Paper2Full.RadialTemplate

/-! An even smooth scalar potential with the same global bound, obtained along a line. -/
open Set Metric Paper3.PoissonMarked
open scoped ContDiff
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 1900000
variable {d : ℕ} [Nonempty (Fin d)]

theorem smooth_radial_profile {w : Space d → ℝ} {M : ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) (hb : ∀ x, w x ∈ Icc 0 M)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → w x = w y) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ r, u r ∈ Icc 0 M) ∧
      (∀ r, u (-r) = u r) ∧ (∀ x, w x = u ‖x‖) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin d)›
  let e : Space d := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by simp only [e,EuclideanSpace.norm_single,norm_one]
  let u := fun r : ℝ => w (r • e)
  have hn (r : ℝ) : ‖r • e‖ = |r| := by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  refine ⟨u,hw.comp (contDiff_id.smul contDiff_const),?_,fun _ => hb _,?_,?_⟩
  · obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0 : Space d)
    refine (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ isClosed_closedBall
    intro r hr'
    have h := hR (subset_tsupport w (show r • e ∈ Function.support w from hr'))
    simpa only [mem_closedBall,dist_zero_right,hn,Real.norm_eq_abs] using h
  · intro r
    exact hr _ _ (by rw [hn,hn,abs_neg])
  · intro x
    exact hr _ _ (by rw [hn,abs_of_nonneg (norm_nonneg _)])

#print axioms smooth_radial_profile
end Paper2.Period
