import Pilot.Paper3Full.PoissonBudget
import Pilot.Paper3Full.PoissonPairDensity
import Pilot.Paper3.GhostLower

/-! Paper 3, finite budget. Remove the pass factors on the cutoff square,
split along the null time diagonal and rescale the resulting integral to
the density of the minimum of two independent truncated exponentials. -/
open MeasureTheory Paper3.PoissonMarked Paper3.Ghost Set Real
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonBudget

/-- The strict triangular halves have equal mass, including when the
nonnegative kernel has infinite integral. -/
theorem symmetric_triangle (μ : Measure ℝ) [SFinite μ] [NoAtoms μ]
    {f : ℝ → ℝ → ℝ≥0∞} (hm : Measurable (Function.uncurry f))
    (hs : ∀ s t, f s t = f t s) :
    (∫⁻ s, ∫⁻ t, f s t ∂μ ∂μ) =
      ∫⁻ s, (∫⁻ t in Ioi s, f s t ∂μ) + (∫⁻ t in Ioi s, f s t ∂μ) ∂μ := by
  let g := fun s t : ℝ => if s < t then f s t else 0
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hm measurable_const
  have hrow (s : ℝ) : (∫⁻ t, g s t ∂μ) = ∫⁻ t in Ioi s, f s t ∂μ := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro t
    by_cases h : s < t <;> simp [g, h]
  have hsplit (s : ℝ) : (∫⁻ t, f s t ∂μ) = (∫⁻ t, g s t ∂μ) + (∫⁻ t, g t s ∂μ) := by
    have hne : ∀ᵐ t ∂μ, t ≠ s := by
      rw [ae_iff]
      simp
    have hgs : Measurable (g s) := hg.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_add_left hgs]
    apply lintegral_congr_ae
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp [g,h,not_lt.mpr h.le,hs s t]
    · simp [g,h,not_lt.mpr h.le]
  have hgm : Measurable (fun s => ∫⁻ t, g s t ∂μ) := hg.lintegral_prod_right'
  have hswap := lintegral_lintegral_swap (μ:=μ) (ν:=μ) (f:=g) hg.aemeasurable
  simp_rw [hsplit, ← hrow]
  rw [lintegral_add_left hgm,lintegral_add_left hgm,← hswap]

theorem cutoff_trim {u : ℝ} (f : ℝ → ℝ≥0∞) (hf : ∀ s, s ∉ Icc 0 u → f s = 0) :
    (∫⁻ s in Ici (0:ℝ), f s) = ∫⁻ s in Icc 0 u, f s := by
  have he : f = (Icc 0 u).indicator f := by
    ext s
    by_cases h : s ∈ Icc 0 u
    · rw [indicator_of_mem h]
    · simp [h,hf s h]
  calc
    _ = ∫⁻ s in Ici (0:ℝ), (Icc 0 u).indicator f s := congrArg (fun g => ∫⁻ s in Ici (0:ℝ), g s) he
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (show Icc 0 u ⊆ Ici 0 from fun _ h => h.1)]

theorem cutoff_square (B L T C : ℝ) :
    pairTime (cutoff B L T) L C =
      ∫⁻ s in Icc 0 (T/B), ∫⁻ t in Icc 0 (T/B),
        ENNReal.ofReal (exp (-B*(s+t) + min s t * C)) := by
  unfold pairTime
  let f := pairKernel (cutoff B L T) L C
  have hs (s : ℝ) (h : s ∉ Icc 0 (T/B)) : (∫⁻ t in Ici (0:ℝ), f s t) = 0 := by
    simp [f,pairKernel,cutoff,h]
  rw [cutoff_trim _ hs]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  have ht (t : ℝ) (h : t ∉ Icc 0 (T/B)) : f s t = 0 := by simp [f,pairKernel,cutoff,h]
  rw [cutoff_trim _ ht]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  unfold f pairKernel cutoff allTime
  rw [indicator_of_mem hs',indicator_of_mem ht',indicator_of_mem (mem_Ici.mpr hs'.1),
    indicator_of_mem (mem_Ici.mpr ht'.1),← exp_add,← exp_add]
  congr 2
  ring

def triangleRow (B T C s : ℝ) : ℝ := exp (-B*s + s*C) * ((exp (-B*s)-exp (-T))/B)

theorem triangleRow_nonneg {B T C s : ℝ} (hB : 0 < B) (hs : s ≤ T/B) :
    0 ≤ triangleRow B T C s := by
  have h : B*s ≤ T := by simpa [mul_comm] using (le_div_iff₀ hB).mp hs
  exact mul_nonneg (exp_pos _).le (div_nonneg (sub_nonneg.mpr
    (exp_le_exp.mpr (by linarith))) hB.le)

theorem triangle_inner {B T C s : ℝ} (hB : 0 < B) (hs : s ∈ Icc 0 (T/B)) :
    (∫⁻ t in Ioi s, ENNReal.ofReal (exp (-B*(s+t) + min s t * C))
      ∂volume.restrict (Icc 0 (T/B))) = ENNReal.ofReal (triangleRow B T C s) := by
  have he : Ioi s ∩ Icc 0 (T/B) = Ioc s (T/B) := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1.le,h.2⟩⟩
  rw [Measure.restrict_restrict measurableSet_Ioi,he]
  have hi : Integrable (fun t : ℝ => exp (-B*t)) (volume.restrict (Ioc s (T/B))) :=
    ((show Continuous (fun t : ℝ => exp (-B*t)) by fun_prop).intervalIntegrable s (T/B)).1
  calc
    _ = ∫⁻ t in Ioc s (T/B), ENNReal.ofReal (exp (-B*s + s*C)) * ENNReal.ofReal (exp (-B*t)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [min_eq_left ht.1.le,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      congr 2
      ring
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop),← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun _ => (exp_pos _).le),← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hB.ne'),integral_exp,
        show -B*(T/B) = -T by field_simp; ring,smul_eq_mul,← ENNReal.ofReal_mul (exp_pos _).le]
      unfold triangleRow
      congr 1
      ring

theorem triangle_outer {B T C : ℝ} (hB : 0 < B) (hT : 0 < T) :
    (∫ s in (0:ℝ)..(T/B), 2 * triangleRow B T C s) = (H T / B)^2 * D T (C/B) := by
  let f := fun x : ℝ => exp (C/B*x) * density T x
  have hx (s : ℝ) : 2 * triangleRow B T C s = (H T ^ 2 / B) * f (B*s) := by
    have hH := (Hpos hT).ne'
    unfold triangleRow f density
    rw [show C/B*(B*s) = s*C by field_simp; ring,neg_mul,exp_add]
    field_simp
    ring
  simp_rw [hx]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hB.ne',
    mul_zero,mul_div_cancel₀ _ hB.ne',smul_eq_mul]
  unfold f
  rw [mgf hT]
  ring

theorem pairTime_cutoff {B L T C : ℝ} (hB : 0 < B) (hT : 0 < T) :
    pairTime (cutoff B L T) L C = ENNReal.ofReal ((H T / B)^2 * D T (C/B)) := by
  let μ := volume.restrict (Icc 0 (T/B))
  let f := fun s t : ℝ => ENNReal.ofReal (exp (-B*(s+t) + min s t * C))
  have hm : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hs (s t : ℝ) : f s t = f t s := by unfold f; rw [add_comm s t,min_comm]
  have hi : Integrable (fun s => 2 * triangleRow B T C s) μ :=
    (show Continuous (fun s => 2 * triangleRow B T C s) by unfold triangleRow; fun_prop
      ).continuousOn.integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[μ] (fun s => 2 * triangleRow B T C s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    exact mul_nonneg (by norm_num) (triangleRow_nonneg hB hs'.2)
  refine (cutoff_square B L T C).trans ((symmetric_triangle μ hm hs).trans ?_)
  rw [← triangle_outer hB hT,intervalIntegral.integral_of_le (div_nonneg hT.le hB.le),
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  have hi' : (∫⁻ t in Ioi s, f s t ∂μ) = ENNReal.ofReal (triangleRow B T C s) :=
    triangle_inner hB hs'
  have hn' : 0 ≤ triangleRow B T C s := triangleRow_nonneg hB hs'.2
  rw [hi',two_mul,ENNReal.ofReal_add hn' hn']

#print axioms symmetric_triangle
#print axioms cutoff_trim
#print axioms cutoff_square
#print axioms triangleRow
#print axioms triangleRow_nonneg
#print axioms triangle_inner
#print axioms triangle_outer
#print axioms pairTime_cutoff
end Paper3.PoissonBudget
end
