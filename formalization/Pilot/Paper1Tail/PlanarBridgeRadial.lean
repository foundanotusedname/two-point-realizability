import Pilot.Paper1Tail.PlanarBridgeBound
import Pilot.Paper1Tail.PlanarAnnuli

/-! Integrating the normalized triangle and scale. Fubini is justified
with an explicit absolute bound of order R⁻². -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε R : ℝ}
set_option maxHeartbeats 1800000

abbrev band (ε R : ℝ) := (triangles ε).prod (volume.restrict (Ico R (100*R)))

def cap (E : Set Plane) (p : Triangle × ℝ) := (p.2^3)⁻¹ * (4 * volume.real E)

theorem cap_int (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u}) (hr : 0 < R)
    (E : Set Plane) : Integrable (cap E) (band ε R) ∧
    (∫ p, cap E p ∂band ε R) ≤ 2 * volume.real E / R^2 := by
  letI := triangles_prob he ht
  have hi : IntegrableOn (fun r : ℝ => (r^3)⁻¹) (Ico R (100*R)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi.mpr (inv_cube_int hr)).mono_set Ico_subset_Ici_self
  have hc : Integrable (cap E) (band ε R) := by
    simpa only [cap,one_mul] using ((integrable_const (μ:=triangles ε) (1:ℝ)).mul_prod
      (hi.integrable.mul_const (4 * volume.real E)))
  refine ⟨hc,?_⟩
  rw [integral_prod _ hc]
  simp only [cap,integral_const,measureReal_univ_eq_one,one_smul]
  rw [integral_mul_const]
  have hi' : (∫ r in Ico R (100*R), (r^3)⁻¹) ≤ ∫ r in Ioi R, (r^3)⁻¹ := by
    rw [Measure.restrict_congr_set (μ:=volume) Ico_ae_eq_Ioc]
    refine setIntegral_mono_set (inv_cube_int hr) ?_ (Filter.Eventually.of_forall fun _ h => h.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h
    have hr' : 0 < r := hr.trans h
    change (0:ℝ) ≤ (r^3)⁻¹
    positivity
  rw [inv_cube_total hr] at hi'
  refine (mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ 4 * volume.real E)).trans_eq ?_
  ring

theorem radial_integral (he : 0 < ε) (ht : closedBall equilateral ε ⊆ {u | Good u}) (hr : 0 < R)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ⊤) :
    Integrable (radial E F) (volume.prod (band ε R)) ∧
    (∫ z, radial E F z ∂volume.prod (band ε R)) = annulus ε R (overlap E F) ∧
    (∫ z, ‖radial E F z‖ ∂volume.prod (band ε R)) ≤ 2 * volume.real E / R^2 := by
  letI := triangles_prob he ht
  have hg : ∀ᵐ p ∂band ε R, Good p.1 ∧ 0 < p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (triangles_good he ht),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)] with p hu hp
    exact ⟨hu,hr.trans_le hp.1⟩
  have hx : ∀ᵐ p ∂band ε R, (∫ x, ‖radial E F (x,p)‖) ≤ cap E p := by
    filter_upwards [hg] with p hp
    exact (radial_slice hE hF hm hp.2 hp.1).2.2
  obtain ⟨hcap,hcap'⟩ := cap_int he ht hr E
  have hi : Integrable (radial E F) (volume.prod (band ε R)) := by
    rw [integrable_prod_iff' (radial_meas hE hF).aestronglyMeasurable]
    refine ⟨hg.mono fun p hp => (radial_slice hE hF hm hp.2 hp.1).1,?_⟩
    refine hcap.mono' (radial_meas hE hF).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hx] with p h
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact h
  refine ⟨hi,?_,?_⟩
  · rw [integral_prod_symm _ hi,integral_prod _ hi.integral_prod_right]
    apply integral_congr_ae
    filter_upwards [triangles_good he ht] with u hu
    apply setIntegral_congr_fun measurableSet_Ico
    intro r h
    exact (radial_slice hE hF hm (hr.trans_le h.1) hu).2.1
  · rw [integral_prod_symm _ hi.norm]
    exact (integral_mono_ae hi.integral_norm_prod_right hcap hx).trans hcap'

#print axioms band
#print axioms cap
#print axioms cap_int
#print axioms radial_integral
end Paper1Tail.Planar.Bridge
end
