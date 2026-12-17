import Pilot.Paper2Full.RadialLower
import Pilot.Paper2Full.RadialFourth

/-! The density error is uniform over all positive box sizes. The same
potentials give a fourth moment bound uniform in box size, translation
of the observation ball, and interaction index. -/
open Filter Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Real Paper2.Period
open scoped ENNReal Topology ContDiff Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem simultaneous_estimates {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hV : generic V) :
    ∃ b : ℝ, 0 < b ∧ (∀ t ∈ DistSet V, b ≤ t) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, 0 < Real.exp ((j:ℝ)^2) ∧
    ∃ v : Space d → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ (DistSet V) ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      (∀ x, ‖x‖ ≤ b/3 → v x = 10*(j:ℝ)^2) ∧
      ∀ M : ℕ, 0 < M →
        let s := latticeBox (basis V) M
        let P := law (volume.restrict s) (ENNReal.ofReal (exp ((j:ℝ)^2))) (fun _ => 1) (repulsion v)
        let r := (m:ℝ)/|(basis V).det|
        IsProbabilityMeasure P ∧ (∫⁻ x, (x.1:ℝ≥0∞) ∂P) ≠ ∞ ∧
          r-η < (∫⁻ x, (x.1:ℝ≥0∞) ∂P).toReal/(volume s).toReal ∧
        ∀ a : Space d, let B := ball a (b/6)
                       let c := volume (ball (0 : Space d) (b/6))
                       (∫⁻ x, (localN B x.2:ℝ≥0∞)^4 ∂P) ≤ 1 + 8*c^2 + 6*c^3 + c^4 := by
  obtain ⟨b,hb,hw,hj⟩ := physical_density_lower hV
  refine ⟨b,hb,hw,?_⟩
  intro η hη
  let r := (m:ℝ) / |(basis V).det|
  have he := (lower_density_limit d r).eventually (lt_mem_nhds (sub_lt_self r hη))
  filter_upwards [hj,he] with j hj' he'
  obtain ⟨hz,v,hc,hs,hbnd,hr,hbad,hzero,hnear,hd⟩ := hj'
  refine ⟨hz,v,hc,hs,hbnd,hr,hbad,hzero,hnear,?_⟩
  intro M hM
  obtain ⟨hp,hfin,hl⟩ := hd M hM
  refine ⟨hp,hfin,lt_of_lt_of_le he' hl,?_⟩
  intro a
  let B := ball a (b/6)
  let μ := (volume : Measure (Space d)).restrict (latticeBox (basis V) M)
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [show μ = volume.restrict (latticeBox (basis V) M) from rfl,Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (box_normalization hV hM).1
  have hn : ∀ x ∈ B, ∀ y ∈ B, v (x-y) = 10*(j:ℝ)^2 := by
    intro x hx y hy
    apply hnear
    rw [← dist_eq_norm]
    exact (dist_triangle_right x y a).trans (by linarith [mem_ball.mp hx,mem_ball.mp hy])
  have hle : μ B ≤ volume (ball (0 : Space d) (b/6)) := by
    have hμ : μ ≤ volume := Measure.restrict_le_self
    refine (hμ B).trans ?_
    change volume (ball a (b/6)) ≤ _
    exact (Measure.addHaar_ball_center _ _ _).le
  refine (local_fourth_bound μ hc.continuous hr (sq_nonneg (j:ℝ)) measurableSet_ball hn).trans ?_
  gcongr

#print axioms simultaneous_estimates
end Paper2.Selection
end
