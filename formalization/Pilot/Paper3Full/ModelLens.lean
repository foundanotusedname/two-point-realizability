import Pilot.Paper3Full.GhostOverlap

/-! Paper 3, energy of the autocorrelation of the Euclidean unit ball.
The cap formula is squared by the fundamental theorem of calculus. Integrating
its layers in the opposite order produces a single radial weight integral. -/
open MeasureTheory Set Metric Paper3.BallSlice Paper3.FPS Paper3.GhostOverlap
noncomputable section
namespace Paper3.ModelLens
set_option maxHeartbeats 1000000

def capTail (d : ℕ) (t : ℝ) := ∫ s in t..1, weight d s

def density (d : ℕ) (t : ℝ) := 2 * weight d t * capTail d t

theorem capTail_deriv (d : ℕ) (t : ℝ) :
    HasDerivAt (capTail d) (-weight d t) t :=
  intervalIntegral.integral_hasDerivAt_left ((cweight d).intervalIntegrable t 1)
    (cweight d).stronglyMeasurable.stronglyMeasurableAtFilter (cweight d).continuousAt

theorem density_cont (d : ℕ) : Continuous (density d) := by
  have hc : Continuous (capTail d) := continuous_iff_continuousAt.mpr
    (fun t => (capTail_deriv d t).continuousAt)
  exact (continuous_const.mul (cweight d)).mul hc

/-- Closed intervals make this identity valid even beyond the support. -/
theorem cap_square (d : ℕ) (a : ℝ) :
    (∫ t in Icc a 1, weight d t)^2 = ∫ t in Icc a 1, density d t := by
  rcases le_or_gt a 1 with h|h
  · have he : (∫ t in a..1, density d t) = -(capTail d 1 ^ 2) - (-(capTail d a ^ 2)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -(capTail d t ^ 2)) _ ((density_cont d).intervalIntegrable _ _)
      intro t _
      convert ((capTail_deriv d t).pow 2).neg using 1
      simp [density]
      ring
    have h1 : capTail d 1 = 0 := by simp [capTail]
    rw [h1] at he
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le h,he]
    simp [capTail]
  · simp [Icc_eq_empty_of_lt h]

theorem unit_conv (d : ℕ) (x : E d) :
    Ghost.conv volume (unitKernel d) x = volume.real (B d ∩ closedBall x 1) := by
  have he : (fun y => unitKernel d y * unitKernel d (x-y)) =
      (B d ∩ closedBall x 1).indicator (fun _ => (1:ℝ)) := by
    funext y
    have hx : x-y ∈ B d ↔ y ∈ closedBall x 1 := by
      rw [B,mem_closedBall,dist_zero_right,mem_closedBall,dist_eq_norm,norm_sub_rev]
    by_cases hy : y ∈ B d <;> simp [unitKernel,indicator,hy,hx]
  rw [Ghost.conv,he]
  exact integral_indicator_one (show MeasurableSet (B d ∩ closedBall x 1) from
    measurableSet_closedBall.inter measurableSet_closedBall)

theorem norm_conv {d : ℕ} (hd : 0 < d) (x : E d) :
    Ghost.conv volume (unitKernel d) x * Z d = V d * ∫ t in Icc (‖x‖/2) 1, weight d t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [unit_conv,lens_volume,ball_volume]
  ring

def layer (d : ℕ) (x : E d) (t : ℝ) :=
  (closedBall (0 : E d) (2*t)).indicator (fun _ => density d t) x

theorem layer_slice (d : ℕ) (x : E d) :
    (∫ t in I, layer d x t) = ∫ t in Icc (‖x‖/2) 1, density d t := by
  have hg : layer d x = (Ici (‖x‖/2)).indicator (density d) := by
    ext t
    simp [layer, indicator,mem_closedBall,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  have hs : I ∩ Ici (‖x‖/2) = Icc (‖x‖/2) 1 := by
    ext t
    simp only [I,mem_inter_iff,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(by positivity : 0 ≤ ‖x‖/2).trans h.1,h.2⟩,h.1⟩⟩
  rw [hg,setIntegral_indicator measurableSet_Ici,hs]

theorem layer_integrable (d : ℕ) :
    Integrable (Function.uncurry (layer d)) (volume.prod (volume.restrict I)) := by
  let S := {p : E d × ℝ | p.1 ∈ closedBall 0 (2*p.2)}
  have hs : MeasurableSet S := by
    simp only [S,mem_closedBall,dist_zero_right]
    exact measurableSet_le measurable_fst.norm (measurable_const.mul measurable_snd)
  have hμ : (volume : Measure (E d)).prod (volume.restrict I) =
      (volume.prod volume).restrict (univ ×ˢ I) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have he : Function.uncurry (layer d) = S.indicator (fun p => density d p.2) := by
    funext p
    simp only [Function.uncurry,layer,indicator,S,mem_setOf_eq]
  rw [he,integrable_indicator_iff hs,IntegrableOn,hμ,Measure.restrict_restrict hs]
  have hc : IntegrableOn (fun p : E d × ℝ => density d p.2)
      (closedBall (0 : E d) 2 ×ˢ I) (volume.prod volume) :=
    ((density_cont d).comp continuous_snd).continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  apply hc.mono_set
  rintro ⟨x,t⟩ ⟨hx,_,ht⟩
  exact ⟨closedBall_subset_closedBall (show 2*t ≤ 2 by linarith [show t ≤ 1 from ht.2]) hx,ht⟩

theorem layer_integral (d : ℕ) :
    (∫ x, ∫ t in I, layer d x t) = V d * (2 * (∫ t in (0:ℝ)..1,
      (2*t)^d * weight d t * (∫ s in t..1, weight d s))) := by
  rw [integral_integral_swap (layer_integrable d), intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
  have h : 0 ≤ t := ht.1
  unfold layer
  rw [integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,
    Measure.addHaar_real_closedBall' volume _ (show 0 ≤ 2*t by positivity),finrank_euclideanSpace_fin]
  unfold density capTail V B
  ring

theorem energy_integrable (d : ℕ) :
    Integrable (fun x => (Ghost.conv volume (unitKernel d) x)^2) := by
  have hJ : Ghost.Good volume (V d) (unitKernel d) :=
    ⟨unit_meas d,unit_box d,unit_integrable d,(unit_mass d).le⟩
  apply ((conv_integrable hJ).mul_const (V d)).mono'
    ((Ghost.conv_meas hJ).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_left (Ghost.conv_box hJ x).2 (Ghost.conv_box hJ x).1

/-- Exact squared convolution energy, including dimension one. -/
theorem energy {d : ℕ} (hd : 0 < d) :
    (∫ x, (Ghost.conv volume (unitKernel d) x)^2) * (Z d)^2 =
    (V d)^3 * (2 * (∫ t in (0:ℝ)..1, (2*t)^d * weight d t *
      (∫ s in t..1, weight d s))) := by
  calc
    _ = (V d)^2 * (∫ x, ∫ t in I, layer d x t) := by
      rw [← integral_mul_const,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_pow,norm_conv hd,mul_pow,cap_square,layer_slice]
    _ = _ := by rw [layer_integral]; ring

#print axioms capTail
#print axioms density
#print axioms capTail_deriv
#print axioms density_cont
#print axioms cap_square
#print axioms unit_conv
#print axioms norm_conv
#print axioms layer
#print axioms layer_slice
#print axioms layer_integrable
#print axioms layer_integral
#print axioms energy_integrable
#print axioms energy
end Paper3.ModelLens
end
