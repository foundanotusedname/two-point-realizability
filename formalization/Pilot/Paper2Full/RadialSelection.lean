import Pilot.Paper2Full.RadialTemplate
import Pilot.Paper2Full.RadialDensity
import Pilot.Paper2Full.RadialVolume
import Pilot.Paper2Full.RadialForbidden

/-! Uniform finite-box choice. The potential is selected once for the
whole template, independently of the phase, number of cells and window. -/
open Filter Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Real
open scoped ENNReal Topology ContDiff Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem finite_selection {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hV : generic V) :
    ∃ b : ℝ, 0 < b ∧ (∀ t ∈ DistSet V, b ≤ t) ∧
    ∀ᶠ j : ℕ in atTop, 0 < Real.exp ((j:ℝ)^2) ∧
    ∃ v : Space d → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ (DistSet V) ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      (∀ x, ‖x‖ ≤ b/3 → v x = 10*(j:ℝ)^2) ∧
      ∀ (u : Fin d → ℝ) (n : ℕ) (g : Fin n ↪ (Fin m × (Fin d → ℤ))) (s : Set (Space d)),
        volume s ≠ ∞ → 0 < volume s →
        (∀ i, ball (euclideanPoint V u (g i)) ((j:ℝ)⁻¹/10) ⊆ s) →
        let P := law (volume.restrict s) (ENNReal.ofReal (exp ((j:ℝ)^2))) (fun _ => 1) (repulsion v)
        let r := (n:ℝ)/(volume s).toReal
        let a := (volume (ball (0 : Space d) ((j:ℝ)⁻¹/10))).toReal
        IsProbabilityMeasure P ∧ (∫⁻ x, (x.1:ℝ≥0∞) ∂P) ≠ ∞ ∧
          r+(r*log a - 1)/(j:ℝ)^2 ≤ (∫⁻ x, (x.1:ℝ≥0∞) ∂P).toReal/(volume s).toReal := by
  obtain ⟨b,hb,hw,hj⟩ := template_potentials hV
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨b,hb,hw,?_⟩
  filter_upwards [hj,ht.eventually (eventually_gt_atTop 0),ht.inv_tendsto_atTop.eventually
    (gt_mem_nhds (show 0 < b/3 by positivity))] with j hj' hp he
  obtain ⟨hz,v,hc,hs,hbnd,hr,hbad,hzero,hnear,_⟩ := hj'
  refine ⟨hz,v,hc,hs,hbnd,hr,hbad,hzero,hnear,?_⟩
  intro u n g s hfin hpos ha
  exact finite_density hfin hpos (inv_pos.mpr hp) he.le hb hw
    (c:=fun i => euclideanPoint V u (g i)) (fun _ _ hn => point_dist_mem hV u (g.injective.ne hn))
    ha hc.continuous hr hzero (pow_pos hp 2)

#print axioms finite_selection
end Paper2.Selection
end
