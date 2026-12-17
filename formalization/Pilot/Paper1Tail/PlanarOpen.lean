import Pilot.Paper1Tail.PlanarEquilateral

/-! The strict inequalities for triangles hold on a neighborhood. -/
open Filter Topology Paper1Tail.Kernel Set
noncomputable section
namespace Paper1Tail.Planar

theorem continuous_area : Continuous area := by
  unfold area cross
  fun_prop

theorem bary_continuous {u : Triangle} (hu : area u ≠ 0) (i : Fin 3) :
    ContinuousAt (fun v => bary v i) u := by
  unfold bary
  apply ContinuousAt.div _ continuous_area.continuousAt hu
  fin_cases i <;> simp [cross] <;> fun_prop

theorem good_open : IsOpen {u | Good u} := by
  rw [isOpen_iff_eventually]
  intro u hu
  change Good u at hu
  change ∀ᶠ v in 𝓝 u, Good v
  unfold Good
  refine (continuous_area.continuousAt.eventually_ne hu.1).and ?_
  refine Filter.Eventually.and (eventually_all.mpr fun i => ?_) ?_
  · exact (bary_continuous hu.1 i).eventually (Ioo_mem_nhds (hu.2.1 i).1 (hu.2.1 i).2)
  refine Filter.Eventually.and (eventually_all.mpr fun i => ?_) ?_
  · exact (show ContinuousAt (fun v : Triangle => ‖v i‖) u from (continuous_apply i).norm.continuousAt).eventually
      (Ioo_mem_nhds (hu.2.2.1 i).1 (hu.2.2.1 i).2)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
  exact (show ContinuousAt (fun v : Triangle => ‖v j - v i‖) u from ((continuous_apply j).sub (continuous_apply i)).norm.continuousAt).eventually
    (Ioo_mem_nhds (hu.2.2.2 i j hij).1 (hu.2.2.2 i j hij).2)

theorem regular_ball : ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall equilateral ε ⊆ {u | Good u} :=
  Metric.nhds_basis_closedBall.mem_iff.mp (good_open.mem_nhds equilateral_good)

#print axioms continuous_area
#print axioms bary_continuous
#print axioms good_open
#print axioms regular_ball
end Paper1Tail.Planar
end
