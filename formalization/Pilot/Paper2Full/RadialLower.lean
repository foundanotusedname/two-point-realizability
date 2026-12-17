import Pilot.Paper2Full.RadialTrialBoxes
import Pilot.Paper2Full.RadialSelection

/-! Paper 2, inequality (lower) in the physical window. The only geometric
input is the algebraic independence of the period and motif matrix. -/
open Filter Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Real Paper2.Period
open scoped ENNReal Topology ContDiff Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d m : ℕ} [Nonempty (Fin d)] [Nonempty (Fin m)]

theorem physical_density_lower {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hV : generic V) :
    ∃ b : ℝ, 0 < b ∧ (∀ t ∈ DistSet V, b ≤ t) ∧
    ∀ᶠ j : ℕ in atTop, 0 < Real.exp ((j:ℝ)^2) ∧
    ∃ v : Space d → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x, v x ∈ Icc 0 (10*(j:ℝ)^2)) ∧
      (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
      (∀ x, ‖x‖ ≤ j → (j:ℝ)⁻¹ ≤ infDist ‖x‖ (DistSet V) → v x = 10*(j:ℝ)^2) ∧
      (∀ x, (j:ℝ)+1 ≤ ‖x‖ ∨ infDist ‖x‖ (DistSet V) ≤ (j:ℝ)⁻¹/3 → v x = 0) ∧
      (∀ x, ‖x‖ ≤ b/3 → v x = 10*(j:ℝ)^2) ∧
      ∀ M : ℕ, 0 < M →
        let s := latticeBox (basis V) M
        let P := law (volume.restrict s) (ENNReal.ofReal (exp ((j:ℝ)^2))) (fun _ => 1) (repulsion v)
        let r := (m:ℝ)/|(basis V).det|
        let a := (volume (ball (0 : Space d) ((j:ℝ)⁻¹/10))).toReal
        IsProbabilityMeasure P ∧ (∫⁻ x, (x.1:ℝ≥0∞) ∂P) ≠ ∞ ∧
          r+(r*log a - 1)/(j:ℝ)^2 ≤ (∫⁻ x, (x.1:ℝ≥0∞) ∂P).toReal/(volume s).toReal := by
  obtain ⟨b,hb,hw,hj⟩ := finite_selection hV
  obtain ⟨u,δ,hδ,ht⟩ := trial_sites hV
  have hc : Tendsto (fun j : ℕ => ((j:ℝ)⁻¹ / 10)) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).inv_tendsto_atTop.div_const 10
  refine ⟨b,hb,hw,?_⟩
  filter_upwards [hj,hc.eventually (gt_mem_nhds hδ)] with j hv he
  obtain ⟨hz,v,hc',hs,hbnd,hr,hbad,hzero,hnear,hd⟩ := hv
  refine ⟨hz,v,hc',hs,hbnd,hr,hbad,hzero,hnear,?_⟩
  intro M hM
  obtain ⟨g,hg⟩ := ht M
  obtain ⟨hf,hp,hn⟩ := box_normalization hV hM
  have hl := hd u _ g _ hf hp (fun i => (ball_subset_ball he.le).trans (hg i))
  dsimp only at hl ⊢
  rw [hn] at hl
  exact hl

#print axioms physical_density_lower
end Paper2.Selection
end
