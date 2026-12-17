import Pilot.Paper3Full.PoissonBudget
import Pilot.Paper3Full.PoissonPairDensity

/-! Exact infinite-time integral of the retained ordered pair kernel. -/
open MeasureTheory Set Real Paper3.PoissonMarked Paper3.PoissonBudget
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonInfiniteTime

def triangle (B C s t : ℝ) : ℝ≥0∞ :=
  (Ioi s).indicator (fun u => ENNReal.ofReal (exp ((C-B)*s)) * ENNReal.ofReal (exp (-B*u))) t

theorem triangle_meas (B C : ℝ) : Measurable (Function.uncurry (triangle B C)) := by
  change Measurable (fun z : ℝ × ℝ => if z.1 < z.2 then
    ENNReal.ofReal (exp ((C-B)*z.1)) * ENNReal.ofReal (exp (-B*z.2)) else 0)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (((measurable_const.mul measurable_fst).exp.ennreal_ofReal).mul
      (measurable_const.mul measurable_snd).exp.ennreal_ofReal) measurable_const

theorem split_kernel (B L C : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hne : t ≠ s) :
    pairKernel (allTime B L) L C s t = triangle B C s t + triangle B C t s := by
  unfold pairKernel allTime triangle
  rw [indicator_of_mem (mem_Ici.mpr hs),indicator_of_mem (mem_Ici.mpr ht)]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [indicator_of_not_mem (show t ∉ Ioi s from not_lt_of_ge h.le), zero_add,
      indicator_of_mem (mem_Ioi.mpr h), min_eq_right h.le,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    ring
  · rw [indicator_of_not_mem (show s ∉ Ioi t from not_lt_of_ge h.le), add_zero,
      indicator_of_mem (mem_Ioi.mpr h), min_eq_left h.le,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    ring

theorem split_integral (B L C : ℝ) :
    pairTime (allTime B L) L C =
      (∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ), triangle B C s t) +
      (∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ), triangle B C s t) := by
  let τ := volume.restrict (Ici (0:ℝ))
  have hm := triangle_meas B C
  have hswap := lintegral_lintegral_swap (μ:=τ) (ν:=τ) (f:=triangle B C) hm.aemeasurable
  have hfirst : Measurable (fun s => ∫⁻ t, triangle B C s t ∂τ) := hm.lintegral_prod_right'
  unfold pairTime
  refine Eq.trans ?_ (congrArg (fun z => (∫⁻ s, ∫⁻ t, triangle B C s t ∂τ ∂τ) + z) hswap.symm)
  dsimp only
  rw [← lintegral_add_left hfirst]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hmeas : Measurable (triangle B C s) := hm.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hmeas]
  apply lintegral_congr_ae
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ s := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae hne] with t ht hts
  exact split_kernel B L C hs ht hts

theorem exp_tail {B : ℝ} (hB : 0 < B) (s : ℝ) :
    (∫⁻ t in Ioi s, ENNReal.ofReal (exp (-B*t))) = ENNReal.ofReal (exp (-B*s) / B) := by
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hB) s
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => (exp_pos _).le),
    integral_exp_mul_Ioi (neg_neg_of_pos hB), neg_div_neg_eq]

theorem triangle_slice {B s : ℝ} (hB : 0 < B) (C : ℝ) (hs : 0 ≤ s) :
    (∫⁻ t in Ici (0:ℝ), triangle B C s t) =
      ENNReal.ofReal (1 / B) * ENNReal.ofReal (exp (-(2*B-C)*s)) := by
  unfold triangle
  rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (show Ioi s ⊆ Ici 0 from fun _ h => hs.trans (le_of_lt h)),
    lintegral_const_mul _ (show Measurable (fun t : ℝ => ENNReal.ofReal (exp (-B*t)))
      from (measurable_const.mul measurable_id).exp.ennreal_ofReal), exp_tail hB,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / B),
    ← mul_div_assoc, ← exp_add, show (C-B)*s + -B*s = -(2*B-C)*s by ring]
  congr 1
  ring

theorem triangle_integral {B C : ℝ} (hB : 0 < B) (hC : C ≤ B) :
    (∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ), triangle B C s t) =
      ENNReal.ofReal (1 / B * (1 / (2*B-C))) := by
  have h : 0 < 2*B-C := by linarith
  calc
    _ = ∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (1 / B) * ENNReal.ofReal (exp (-(2*B-C)*s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact triangle_slice hB C hs
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (fun t : ℝ => ENNReal.ofReal (exp (-(2*B-C)*t)))
        from (measurable_const.mul measurable_id).exp.ennreal_ofReal),
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,exp_tail h,mul_zero,exp_zero,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / B)]

theorem allTime_pair {B C : ℝ} (hB : 0 < B) (hC : C ≤ B) (L : ℝ) :
    pairTime (allTime B L) L C = ENNReal.ofReal ((1 / B)^2 * (2 / (2 - C / B))) := by
  have h : 0 < 2*B-C := by linarith
  have hn : 0 ≤ 1 / B * (1 / (2*B-C)) := by positivity
  have hd : 0 < 2 - C/B := by rw [sub_pos, div_lt_iff₀ hB]; linarith
  rw [split_integral,triangle_integral hB hC,← ENNReal.ofReal_add hn hn]
  congr 1
  field_simp
  ring

#print axioms triangle_meas
#print axioms split_kernel
#print axioms split_integral
#print axioms exp_tail
#print axioms triangle_slice
#print axioms triangle_integral
#print axioms allTime_pair
end Paper3.PoissonInfiniteTime
end
