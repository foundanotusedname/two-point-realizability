import Pilot.Paper1Tail.PlanarCandidate

/-! Integrate out all three recipients over one annulus. The proof
supplies absolute integrability before using the change of variables. -/
open MeasureTheory Set Metric Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
set_option maxHeartbeats 450000
variable {ε R M : ℝ} (he : 0 < ε) (hs : closedBall equilateral ε ⊆ {u | Good u})
  (hr : 0 < R) (x : Plane) {f : Triangle → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ M)
include he hs hr

theorem cost_ball (y : Triangle) {r : ℝ} (h : r ∈ Ico R (100*R)) (hc : cost ε x y r ≠ 0) :
    y ∈ ball (fun _ => x) (2*100*R) := by
  have hu : normalized x r y ∈ tube ε := by
    by_contra hn
    exact hc (by rw [cost,density,indicator_of_not_mem hn,mul_zero])
  have hpos := hr.trans_le h.1
  rw [mem_ball,dist_pi_lt_iff (by positivity : 0 < 2*100*R)]
  intro j
  have huj := (show Good _ from tube_good he hs hu).2.2.1 j
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),← dist_eq_norm,
    ← div_eq_inv_mul] at huj
  change dist (y j) x < _
  linarith [(div_lt_iff₀ hpos).mp huj.2,h.2]

omit he hs hr in
theorem rectangle_integrable {E : Type} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {A : Set E} (hA : MeasurableSet A) (hμ : μ A < ⊤) {L U C : ℝ}
    (F : E × ℝ → ℝ) (hm : Measurable F)
    (hb : ∀ y r, r ∈ Ico L U → |F (y,r)| ≤ A.indicator (fun _ => C) y) :
    Integrable F (μ.prod (volume.restrict (Ico L U))) := by
  have hx : Integrable (A.indicator (fun _ => C)) μ :=
    (integrable_indicator_iff hA).mpr (integrableOn_const.mpr (Or.inr hμ))
  have ht : IntegrableOn (fun _ => (1:ℝ)) (Ico L U) :=
    integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
  refine (hx.mul_prod ht.integrable).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)] with z hz
  rw [Real.norm_eq_abs,mul_one]
  exact hb z.1 z.2 hz

omit he hs hr in
theorem source_meas (ε : ℝ) (x : Plane) : Measurable (fun z : Triangle × ℝ => cost ε x z.1 z.2) := by
  have hn : Measurable (fun z : Triangle × ℝ => normalized x z.2 z.1) := by
    apply measurable_pi_lambda
    intro j
    unfold normalized
    fun_prop
  exact (measurable_snd.pow_const 9).inv.mul
    ((measurable_const.indicator (tube_open ε).measurableSet).comp hn)

include hf hb in
theorem recipient_integrable : Integrable (fun z : Triangle × ℝ => cost ε x z.1 z.2 * f z.1)
    (volume.prod (volume.restrict (Ico R (100*R)))) := by
  let D : Set Triangle := ball (fun _ => x) (2*100*R)
  refine rectangle_integrable (A:=D) (C:=(R^9)⁻¹ * height ε * M) measurableSet_ball
    measure_ball_lt_top _ ((source_meas ε x).mul (hf.comp measurable_fst)) ?_
  intro y r h
  obtain ⟨h₀,h₁⟩ := cost_bounds ε hr x y h.1
  rw [abs_mul,abs_of_nonneg h₀]
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy]
    exact mul_le_mul h₁ (hb _) (abs_nonneg _) (h₀.trans h₁)
  · have hz' : cost ε x y r = 0 := Classical.byContradiction fun hn => hy (cost_ball he hs hr x y h hn)
    rw [indicator_of_not_mem hy,hz',zero_mul]

include hf hb in
theorem recipient_integral : (∫ y, candidate ε R x y * f y) =
    ∫ r in Ico R (100*R), (r^3)⁻¹ * ∫ u, f (points x r u) ∂triangles ε := by
  simp only [candidate,← integral_mul_const]
  rw [integral_integral_swap (f:=fun y r => cost ε x y r * f y) (recipient_integrable he hs hr x hf hb)]
  refine setIntegral_congr_fun measurableSet_Ico ?_
  intro r h
  exact recipient_density ε x (hr.trans_le h.1) f

#print axioms cost_ball
#print axioms rectangle_integrable
#print axioms source_meas
#print axioms recipient_integrable
#print axioms recipient_integral
end Paper1Tail.Planar
end
