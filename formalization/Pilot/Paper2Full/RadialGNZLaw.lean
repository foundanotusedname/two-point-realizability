import Pilot.Paper2Full.RadialBoxInsert
import Pilot.Paper2Full.RadialView

/-! Transport the subwindow insertion formula to the law of counting
measures. The test sees all points, including those outside the window. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2400000
variable {d : ℕ}

def particlesOf (x : Box (Space d)) := fill 0 x.2

theorem particlesOf_measurable (d : ℕ) : Measurable (particlesOf (d:=d)) :=
  on_strata (fun n => fill_meas 0 n)

theorem window_field_measurable {v : Space d → ℝ} (hv : Continuous v) (a : Space d) :
    Measurable (fun ξ : Measure (Space d) =>
      field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0) ξ a) := by
  exact factor_meas.comp ((Measure.measurable_lintegral
    (hv.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal).prodMk
    (Measure.measurable_lintegral measurable_const))

theorem window_insert_law (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {z : ℝ≥0∞} (hz : z ≠ ∞) {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {s : Set (Space d)} (hs : MeasurableSet s)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    let P := (law μ z (fun _ => 1) (repulsion v)).map particlesOf
    let U := field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)
    (∫⁻ ξ, ξ s * H ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, z * U ξ a * H (ξ + Measure.dirac a) ∂P ∂μ := by
  intro P U
  have hF : Measurable (fun ξ : Measure (Space d) => ξ s * H ξ) := (Measure.measurable_coe hs).mul hh
  unfold P
  rw [lintegral_map hF (particlesOf_measurable d)]
  refine (repulsive_window_insert μ hz hv hr hs hh).trans ?_
  apply lintegral_congr
  intro a
  have hm : Measurable (fun ξ : Measure (Space d) => z * U ξ a * H (ξ + Measure.dirac a)) :=
    (measurable_const.mul (window_field_measurable hv a)).mul (hh.comp (measurable_id.add measurable_const))
  exact (lintegral_map hm (particlesOf_measurable d)).symm

#print axioms particlesOf_measurable
#print axioms window_field_measurable
#print axioms window_insert_law
end Paper2.Selection
end
