import Pilot.Paper1Tail.PlanarBridgeRadial

/-! The actual signed candidate test, integrated in the original physical
coordinates. The same change of variables is carried out on its norm. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε R : ℝ}
set_option maxHeartbeats 1800000

theorem test_section (hE : MeasurableSet E) (hF : MeasurableSet F) (x : Plane) :
    Measurable (test E F x) := (test_meas hE hF).comp (measurable_const.prodMk measurable_id)

theorem weighted_section (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hr : 0 < R) (hE : MeasurableSet E) (hF : MeasurableSet F) (x : Plane) :
    Integrable (fun y => weighted ε R E F (x,y)) := by
  have hi := (recipient_integrable he ht hr x (test_section hE hF x) (test_bound E F x)).integral_prod_left
  simpa only [weighted_eq he ht hr,candidate,integral_mul_const] using hi

theorem weighted_section_eq (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hr : 0 < R) (hE : MeasurableSet E) (hF : MeasurableSet F) (x : Plane)
    (hi : Integrable (fun p => radial E F (x,p)) (band ε R)) :
    (∫ y, weighted ε R E F (x,y)) = (∫ p, radial E F (x,p) ∂band ε R) ∧
    (∫ y, ‖weighted ε R E F (x,y)‖) = (∫ p, ‖radial E F (x,p)‖ ∂band ε R) := by
  letI := triangles_prob he ht
  have hf := test_section hE hF x
  have hb := test_bound E F x
  constructor
  · simp only [weighted_eq he ht hr]
    rw [recipient_integral he ht hr x hf hb,integral_prod_symm _ hi]
    refine setIntegral_congr_fun measurableSet_Ico fun r _ => ?_
    rw [← integral_const_mul]
    rfl
  · have hb' (y) : |‖test E F x y‖| ≤ 4 := by simpa using hb y
    have hnorm (y) : ‖weighted ε R E F (x,y)‖ = candidate ε R x y * ‖test E F x y‖ := by
      rw [weighted_eq he ht hr,norm_mul,Real.norm_of_nonneg (candidate_bounds ε hr x y).1]
    simp only [hnorm]
    rw [recipient_integral he ht hr x hf.norm hb',integral_prod_symm _ hi.norm]
    refine setIntegral_congr_fun measurableSet_Ico fun r h => ?_
    have hp := hr.trans_le h.1
    rw [← integral_const_mul]
    simp only [radial,norm_mul,Real.norm_of_nonneg (show 0 ≤ (r^3)⁻¹ by positivity)]

theorem weighted_integral (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u})
    (hr : 0 < R) (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ⊤) :
    Integrable (weighted ε R E F) ∧
    (∫ z, weighted ε R E F z) = annulus ε R (overlap E F) ∧
    (∫ z, ‖weighted ε R E F z‖) ≤ 2 * volume.real E / R^2 := by
  letI := triangles_prob he ht
  obtain ⟨hi,hI,hB⟩ := radial_integral he ht hr hE hF hm
  have hh := hi.prod_right_ae.mono fun x hx => weighted_section_eq he ht hr hE hF x hx
  have h₁ : (fun x => ∫ y, weighted ε R E F (x,y)) =ᵐ[volume]
      (fun x => ∫ p, radial E F (x,p) ∂band ε R) := hh.mono fun _ h => h.1
  have h₂ : (fun x => ∫ y, ‖weighted ε R E F (x,y)‖) =ᵐ[volume]
      (fun x => ∫ p, ‖radial E F (x,p)‖ ∂band ε R) := hh.mono fun _ h => h.2
  have hw : Integrable (weighted ε R E F) (volume.prod volume) :=
    (integrable_prod_iff (weighted_meas ε R hE hF).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (weighted_section he ht hr hE hF),hi.integral_norm_prod_left.congr h₂.symm⟩
  refine ⟨hw,?_,?_⟩
  · rw [← hI,Measure.volume_eq_prod Plane Triangle,integral_prod _ hw,integral_prod _ hi,integral_congr_ae h₁]
  · rw [integral_prod _ hi.norm] at hB
    rw [Measure.volume_eq_prod Plane Triangle,integral_prod _ hw.norm,integral_congr_ae h₂]
    exact hB

#print axioms test_section
#print axioms weighted_section
#print axioms weighted_section_eq
#print axioms weighted_integral
end Paper1Tail.Planar.Bridge
end
