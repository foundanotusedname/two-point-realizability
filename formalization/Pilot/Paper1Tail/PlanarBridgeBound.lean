import Pilot.Paper1Tail.PlanarBridgeCharge
import Pilot.Paper1Tail.PlanarAverage

/-! A uniform L¹ bound in the source variable. The second cell needs no
volume bound. This provides a geometric, summable bound over the annuli. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {E F : Set Plane} {ε R : ℝ}
set_option maxHeartbeats 1600000

theorem pair_norm (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ⊤)
    (t : Template) (r : ℝ) :
    (∫ x, ‖signedCell t r E x * signedCell t r F x‖) ≤ 4 * volume.real E := by
  let b (i : Idx) (x : Plane) := |t.q i| * cell E (x + r • t.u i)
  have hi : Integrable (cell E) := (integrable_indicator_iff hE).mpr
    (integrableOn_const.mpr (Or.inr hm.lt_top))
  have hb (i) : Integrable (b i) :=
    (((measurePreserving_add_right volume (r • t.u i)).integrable_comp hi.aestronglyMeasurable).mpr
      hi).const_mul _
  have hsum := integrable_finset_sum Finset.univ (fun i _ => hb i)
  refine (integral_mono (pair_integral hE hF hm t r).1.norm (hsum.mul_const 2) ?_).trans_eq ?_
  · intro x
    change ‖signedCell t r E x * signedCell t r F x‖ ≤ (∑ i, b i x) * 2
    rw [Real.norm_eq_abs,abs_mul]
    refine mul_le_mul ?_ (signed_bound _ _ _ _) (abs_nonneg _) ?_
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_of_nonneg (cell_bounds _ _).1]
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (cell_bounds _ _).1
  · rw [integral_mul_const,integral_finset_sum _ (fun i _ => hb i)]
    have hh (i) : (∫ x, b i x) = |t.q i| * volume.real E := by
      rw [show b i = fun x => |t.q i| * cell E (x + r • t.u i) from rfl,
        integral_const_mul,integral_add_right_eq_self,cell,integral_indicator_const _ hE,smul_eq_mul,mul_one]
    simp only [hh,← Finset.sum_mul,t.absolute_mass]
    ring

def radial (E F : Set Plane) (p : Plane × Triangle × ℝ) :=
  (p.2.2^3)⁻¹ * test E F p.1 (points p.1 p.2.2 p.2.1)

theorem radial_meas (hE : MeasurableSet E) (hF : MeasurableSet F) : Measurable (radial E F) := by
  have hp : Measurable (fun p : Plane × Triangle × ℝ => points p.1 p.2.2 p.2.1) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold points
    fun_prop
  exact ((measurable_snd.comp measurable_snd).pow_const 3).inv.mul
    ((test_meas hE hF).comp (measurable_fst.prodMk hp))

theorem radial_slice (hE : MeasurableSet E) (hF : MeasurableSet F) (hm : volume E ≠ ⊤)
    {r : ℝ} (hr : 0 < r) {u : Triangle} (hu : Good u) :
    Integrable (fun x => radial E F (x,u,r)) ∧
    (∫ x, radial E F (x,u,r)) = (r^3)⁻¹ * pairSum (template u) r (overlap E F) ∧
    (∫ x, ‖radial E F (x,u,r)‖) ≤ (r^3)⁻¹ * (4 * volume.real E) := by
  obtain ⟨hi,he⟩ := pair_integral hE hF hm (template u) r
  simp only [radial,fun x => test_points E F x hr hu]
  refine ⟨hi.const_mul _,by rw [integral_const_mul,he],?_⟩
  simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < (r^3)⁻¹ by positivity)]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Real.norm_eq_abs,norm_mul,abs_mul] using pair_norm hE hF hm (template u) r

#print axioms pair_norm
#print axioms radial
#print axioms radial_meas
#print axioms radial_slice
end Paper1Tail.Planar.Bridge
end
