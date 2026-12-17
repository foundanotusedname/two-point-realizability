import Pilot.Paper1Tail.PlanarCircle
import Pilot.Paper1Tail.PlanarAction

/-! Average the extra rotation inside the scale integral, justifying
both the finite sum and the improper-integral interchange. -/
open MeasureTheory Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {M S : ℝ} {f : Plane → ℝ}

theorem pair_spin (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (t : Template) (r : ℝ) :
    (∫ a, pairSum t r (fun z => f (spin a z)) ∂directions) =
      pairSum t r (fun z => circular f ‖z‖) := by
  have hi (i j : Idx) : Integrable (fun a => t.q i * t.q j *
      f (spin a (r • (t.u j - t.u i)))) directions := by
    refine Integrable.const_mul ((integrable_const M).mono' ?_ ?_) _
    · exact (hf.comp (spin_continuous.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _
  unfold pairSum
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,circular_spin]

theorem spin_pair_meas (hf : Measurable f) (z : Plane) :
    Measurable (fun p : Circle × ℝ => f (spin p.1 (p.2 • z))) := by
  have h : Continuous (fun p : Circle × ℝ => (p.1,p.2 • z)) :=
    continuous_fst.prodMk (continuous_snd.smul continuous_const)
  have h₀ := hf.comp (spin_continuous.comp h).measurable
  simpa only [Function.comp_def] using h₀

theorem spin_int (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (t : Template) :
    Integrable (fun p : Circle × ℝ => (p.2^3)⁻¹ * pairSum t p.2 (fun z => f (spin p.1 z)))
      (directions.prod (volume.restrict (Ioi S))) := by
  have hm : Measurable (fun p : Circle × ℝ => (p.2^3)⁻¹ * pairSum t p.2 (fun z => f (spin p.1 z))) := by
    refine (measurable_snd.pow_const 3).inv.mul ?_
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact measurable_const.mul (spin_pair_meas hf (t.u j - t.u i))
  refine ((integrable_const (μ:=directions) (4*M)).mul_prod (inv_cube_int hs).integrable).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
  have hr : 0 < p.2 := hs.trans hp
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < (p.2^3)⁻¹ by positivity),mul_comm (4*M)]
  exact mul_le_mul_of_nonneg_left (pair_bound t p.2 (f:=fun z => f (spin p.1 z)) (fun _ => hb _)) (by positivity)

theorem test_spin (hs : 0 < S) (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (t : Template) :
    (∫ a, t.test S (fun z => f (spin a z)) ∂directions) = t.test S (fun z => circular f ‖z‖) := by
  have hi := spin_int hs hf hb t
  change (∫ a, (∫ r in Ioi S, (r^3)⁻¹ * pairSum t r (fun z => f (spin a z))) ∂directions) = _
  rw [integral_integral_swap (f:=fun a r => (r^3)⁻¹ * pairSum t r (fun z => f (spin a z))) hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  change (∫ a, (r^3)⁻¹ * pairSum t r (fun z => f (spin a z)) ∂directions) =
    (r^3)⁻¹ * pairSum t r (fun z => circular f ‖z‖)
  rw [integral_const_mul,pair_spin hf hb]

#print axioms pair_spin
#print axioms spin_pair_meas
#print axioms spin_int
#print axioms test_spin
end Paper1Tail.Planar
end
