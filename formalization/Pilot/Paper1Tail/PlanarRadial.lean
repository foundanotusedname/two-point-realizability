import Pilot.Paper1Tail.PlanarAction
import Pilot.Paper1Tail.PolarDensity

/-! Simultaneously changing radius in the finitely many signed terms
keeps their exact cutoffs. Every integrability condition follows from a
bounded measurable radial test. -/
open MeasureTheory Set Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar
variable {S M : ℝ} {g : ℝ → ℝ}

theorem weighted_int (hs : 0 < S) (hg : Measurable g) (hb : ∀ x, |g x| ≤ M) :
    IntegrableOn (fun r => (r^3)⁻¹ * g r) (Ioi S) := by
  refine ((inv_cube_int hs).integrable.mul_const M).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hs.trans hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < (r^3)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

theorem cut_int (hs : 0 < S) (hg : Measurable g) (hb : ∀ x, |g x| ≤ M)
    (t : Template) (i j : Idx) :
    Integrable (fun r => t.cut S r i j * ((r^3)⁻¹ * g r)) := by
  by_cases h : i = j
  · subst j; simp [Template.cut,Template.term]
  have hl : 0 < ‖t.u j - t.u i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (t.u_injective.ne (Ne.symm h)))
  have hi := (integrableOn_Ici_iff_integrableOn_Ioi.mpr (weighted_int (mul_pos hs hl) hg hb))
  have he (r) : t.cut S r i j * ((r^3)⁻¹ * g r) = t.term i j *
      (Ici (S*‖t.u j - t.u i‖)).indicator (fun y => (y^3)⁻¹ * g y) r := by
    simp only [Template.cut,Set.indicator,mem_Ici]
    split <;> simp
  simp_rw [he]
  exact ((integrable_indicator_iff measurableSet_Ici).mpr hi).const_mul _

theorem change_edge (hg0 : g 0 = 0) (t : Template) (i j : Idx) (S : ℝ) :
    (∫ r in Ioi S, (t.q i * t.q j) * ((r^3)⁻¹ * g (r * ‖t.u j - t.u i‖))) =
    ∫ r, t.cut S r i j * ((r^3)⁻¹ * g r) := by
  by_cases h : i = j
  · subst j; simp [hg0,Template.cut,Template.term]
  have hl : 0 < ‖t.u j - t.u i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (t.u_injective.ne (Ne.symm h)))
  rw [integral_const_mul,Polar.radial_substitution g _ _ hl,← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  simp only [Template.cut,Template.term,Set.indicator,mem_Ici]
  split <;> ring

theorem radial_formula (hs : 0 < S) (hg : Measurable g) (hb : ∀ x, |g x| ≤ M)
    (hg0 : g 0 = 0) (t : Template) :
    t.test S (fun z => g ‖z‖) = ∫ r, t.phi S r * ((r^3)⁻¹ * g r) := by
  let a (i j : Idx) (r : ℝ) := (t.q i * t.q j) * ((r^3)⁻¹ * g (r * ‖t.u j - t.u i‖))
  have ha (i j) : IntegrableOn (a i j) (Ioi S) :=
    (weighted_int hs (hg.comp (measurable_id.mul measurable_const)) (fun _ => hb _)).integrable.const_mul _
  have he : t.test S (fun z => g ‖z‖) = ∫ r in Ioi S, ∑ i, ∑ j, a i j r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [Finset.mul_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (hs.trans hr)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold a; ring
  rw [he,integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ha i j))]
  simp only [Template.phi,Finset.sum_mul]
  have hi := cut_int hs hg hb t
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => ha i j),integral_finset_sum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => change_edge hg0 t i j S

#print axioms weighted_int
#print axioms cut_int
#print axioms change_edge
#print axioms radial_formula
end Paper1Tail.Planar
end
