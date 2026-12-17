import Pilot.Paper3Full.PoissonFactorial
import Pilot.Paper3Full.GhostOverlap
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Group.LIntegral

/-! Paper 3, converse in the optimization criterion. Identify the displacement
density from the factorial measure. The common-blocker enhancement is at
least one, so positive output intensity forces the blocking kernel to equal
one almost everywhere in the core, before any normalization by its mass. -/
open MeasureTheory Set Filter Real Paper3.PoissonPartition Paper3.GhostOverlap
open Paper3.BallSlice (B V)
open scoped ENNReal Convolution
noncomputable section
namespace Paper3.PoissonMarked
variable {d : ℕ} {p : ℝ → ℝ} {b : Space d → ℝ} {ρ : ℝ}

def displacementTest (A : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  (B d).indicator (fun _ => (1:ℝ≥0∞)) x * A.indicator (fun _ => (1:ℝ≥0∞)) (x-y)

theorem displacementTest_meas {A : Set (Space d)} (hA : MeasurableSet A) :
    Measurable (Function.uncurry (displacementTest A)) := by
  have hB : MeasurableSet (B d) := measurableSet_closedBall
  exact ((measurable_const.indicator hB).comp measurable_fst).mul
    ((measurable_const.indicator hA).comp (measurable_fst.sub measurable_snd))

theorem displacement_integral {A : Set (Space d)} (hA : MeasurableSet A) {f : Space d → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, displacementTest A x y * f (x-y)) = volume (B d) * ∫⁻ z in A, f z := by
  let u := (B d).indicator (fun _ => (1:ℝ≥0∞))
  have hB : MeasurableSet (B d) := measurableSet_closedBall
  have hu : Measurable u := measurable_const.indicator hB
  have hv (x : Space d) : Measurable (fun y => A.indicator f (x-y)) :=
    (hf.indicator hA).comp (measurable_const.sub measurable_id)
  have he (x y : Space d) : displacementTest A x y * f (x-y) = u x * A.indicator f (x-y) := by
    by_cases h : x-y ∈ A <;> simp [displacementTest,u,h,mul_assoc]
  have hrow (x : Space d) : (∫⁻ y, displacementTest A x y * f (x-y)) =
      u x * ∫⁻ z in A, f z := by
    simp_rw [he]
    rw [lintegral_const_mul _ (hv x),lintegral_sub_left_eq_self (A.indicator f) x,
      lintegral_indicator hA]
  simp_rw [hrow]
  rw [lintegral_mul_const _ hu]
  unfold u
  rw [lintegral_indicator hB,setLIntegral_one]

theorem displacement_unique {f g : Space d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ w : Space d → Space d → ℝ≥0∞, Measurable (Function.uncurry w) →
      (∫⁻ x, ∫⁻ y, w x y * f (x-y)) = ∫⁻ x, ∫⁻ y, w x y * g (x-y)) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg
  intro A hA _
  have h := he (displacementTest A) (displacementTest_meas hA)
  rw [displacement_integral hA hf,displacement_integral hA hg] at h
  have hpos : 0 < volume (B d) := Metric.measure_closedBall_pos volume _ zero_lt_one
  have hfin : volume (B d) < ∞ := measure_closedBall_lt_top
  exact (ENNReal.mul_right_inj hpos.ne' hfin.ne).mp h

/-- No sign or strict positivity assumption on the budget L. -/
theorem mass_sq_le_pairTime (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (L : ℝ) {C : ℝ} (hC : 0 ≤ C) : (mass p L)^2 ≤ pairTime p L C := by
  let f := fun t => ENNReal.ofReal (p t) * ENNReal.ofReal (exp (-(t*L)))
  have hf : Measurable f := hp.ennreal_ofReal.mul (measurable_id.mul_const L).neg.exp.ennreal_ofReal
  have hsq : (mass p L)^2 = ∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ), f s * f t := by
    simp_rw [lintegral_const_mul _ hf]
    rw [lintegral_mul_const _ hf,sq]
    rfl
  rw [hsq,pairTime]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hst : 0 ≤ min s t * C := mul_nonneg (le_min hs ht) hC
  unfold f pairKernel
  rw [← ENNReal.ofReal_mul (bp s).1,← ENNReal.ofReal_mul (bp t).1,
    ← ENNReal.ofReal_mul (mul_nonneg (bp s).1 (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_mul_mul_comm (p s),← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (mul_nonneg (bp s).1 (bp t).1)

theorem core_from_zero (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hb : ∀ x, b x ∈ Icc (0:ℝ) 1) (hmass : 0 < mass p (∫ x, b x)) (x : Space d)
    (hz : pairDensity p b x = 0) : b x = 1 := by
  have hC : 0 ≤ (b ⋆ b) x := by
    change 0 ≤ ∫ y, b y * b (x-y)
    exact integral_nonneg fun y => mul_nonneg (hb y).1 (hb (x-y)).1
  have h2 : 0 < (mass p (∫ x, b x))^2 := pos_iff_ne_zero.mpr (pow_ne_zero _ hmass.ne')
  have ht := lt_of_lt_of_le h2 (mass_sq_le_pairTime hp bp _ hC)
  unfold pairDensity at hz
  have he := (mul_eq_zero.mp hz).resolve_right ht.ne'
  exact le_antisymm (hb x).2 (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp he))

theorem core_mass_lower (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (hcore : ∀ᵐ x ∂volume, ‖x‖ ≤ 1 → b x = 1) : V d ≤ ∫ x, b x := by
  rw [← unit_mass]
  apply integral_mono_ae (unit_integrable d) hi
  filter_upwards [hcore] with x hx
  by_cases h : ‖x‖ ≤ 1
  · simp [unitKernel,B,Metric.mem_closedBall,dist_zero_right,h,hx h]
  · simpa [unitKernel,B,Metric.mem_closedBall,dist_zero_right,h] using (hb x).1

theorem core_of_step_density (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (hmass : 0 < mass p (∫ x, b x))
    (he : pairDensity p b =ᵐ[volume] (fun x => if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2))) :
    (∀ᵐ x ∂volume, ‖x‖ ≤ 1 → b x = 1) ∧ V d ≤ ∫ x, b x := by
  have hcore : ∀ᵐ x ∂volume, ‖x‖ ≤ 1 → b x = 1 := by
    filter_upwards [he] with x hx h
    exact core_from_zero hp bp hb hmass x (hx.trans (if_pos h))
  exact ⟨hcore,core_mass_lower hi hb hcore⟩

/-- Recover both the a.e. step density and the strictly positive budget
from the two moment identities on the actual output process. -/
theorem output_step_converse (hd : 0 < d) (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hm : Measurable b) (hi : Integrable b) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (he : ∀ x, b (-x) = b x) (hρ : 0 < ρ)
    (hfirst : (∫⁻ z, output p b z (B d) ∂sampleLaw (intensity d)) =
      volume (B d) * ENNReal.ofReal ρ)
    (hsecond : ∀ w : Space d → Space d → ℝ≥0∞, Measurable (Function.uncurry w) →
      (∫⁻ z, factorialTwo (output p b z) w ∂sampleLaw (intensity d)) =
        ∫⁻ x, ∫⁻ y, w x y * (if ‖x-y‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2))) :
    mass p (∫ x, b x) = ENNReal.ofReal ρ ∧
      (pairDensity p b =ᵐ[volume] (fun x => if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2))) ∧
      (∀ᵐ x ∂volume, ‖x‖ ≤ 1 → b x = 1) ∧ V d ≤ ∫ x, b x := by
  have hpos : 0 < volume (B d) := Metric.measure_closedBall_pos volume _ zero_lt_one
  have hfin : volume (B d) < ∞ := measure_closedBall_lt_top
  rw [mean_window hp bp hm hi hb (show MeasurableSet (B d) from measurableSet_closedBall)] at hfirst
  have hmass := (ENNReal.mul_right_inj hpos.ne' hfin.ne).mp hfirst
  have hmpos : 0 < mass p (∫ x, b x) := hmass.symm ▸ ENNReal.ofReal_pos.mpr hρ
  have hs : pairDensity p b =ᵐ[volume] (fun x => if ‖x‖ ≤ 1 then 0 else ENNReal.ofReal (ρ^2)) := by
    refine displacement_unique (pairDensity_meas hp hm) ?_ (fun w hw => ?_)
    · exact Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
        measurable_const measurable_const
    · exact (output_factorial_density hd hp bp hm hi hb he hw).symm.trans (hsecond w hw)
  exact ⟨hmass,hs,core_of_step_density hp bp hi hb hmpos hs⟩

#print axioms displacementTest
#print axioms displacementTest_meas
#print axioms displacement_integral
#print axioms displacement_unique
#print axioms mass_sq_le_pairTime
#print axioms core_from_zero
#print axioms core_mass_lower
#print axioms core_of_step_density
#print axioms output_step_converse
end Paper3.PoissonMarked
end
