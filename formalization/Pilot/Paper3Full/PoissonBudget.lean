import Pilot.Paper3Full.PoissonLocal

/-! Exact intensity for the finite budget pass rule and its untruncated endpoint. -/
open MeasureTheory Paper3.PoissonMarked Set Real
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonBudget

def allTime (B L t : ℝ) : ℝ := (Ici (0:ℝ)).indicator (fun u => exp (-(B-L)*u)) t

def cutoff (B L T t : ℝ) : ℝ := (Icc 0 (T/B)).indicator (allTime B L) t

theorem allTime_meas (B L : ℝ) : Measurable (allTime B L) :=
  (measurable_const.mul measurable_id).exp.indicator measurableSet_Ici

theorem cutoff_meas (B L T : ℝ) : Measurable (cutoff B L T) :=
  (allTime_meas B L).indicator measurableSet_Icc

theorem allTime_mem {B L : ℝ} (h : L ≤ B) (t : ℝ) : allTime B L t ∈ Icc (0:ℝ) 1 := by
  by_cases ht : 0 ≤ t
  · rw [allTime,indicator_of_mem (mem_Ici.mpr ht)]
    exact (Paper3.PoissonWindow.pass_law h ht).1
  · simp [allTime,ht]

theorem cutoff_mem {B L : ℝ} (h : L ≤ B) (T t : ℝ) : cutoff B L T t ∈ Icc (0:ℝ) 1 := by
  by_cases ht : t ∈ Icc 0 (T/B)
  · rw [cutoff,indicator_of_mem ht]
    exact allTime_mem h t
  · simp [cutoff,ht]

theorem cancel {B L t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (allTime B L t) * ENNReal.ofReal (exp (-(t*L))) =
      ENNReal.ofReal (exp (-B*t)) := by
  rw [allTime,indicator_of_mem (mem_Ici.mpr ht),← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem allTime_mass {B : ℝ} (hB : 0 < B) (L : ℝ) :
    mass (allTime B L) L = ENNReal.ofReal (1/B) := by
  unfold mass
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hB) 0
  calc
    _ = ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (exp (-B*t)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact cancel ht
    _ = _ := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => (exp_pos _).le),
        integral_exp_mul_Ioi (neg_neg_of_pos hB)]
      simp

theorem cutoff_mass {B T : ℝ} (hB : 0 < B) (hT : 0 ≤ T) (L : ℝ) :
    mass (cutoff B L T) L = ENNReal.ofReal ((1-exp (-T))/B) := by
  have hi : Integrable (fun t : ℝ => exp (-B*t)) (volume.restrict (Icc 0 (T/B))) :=
    (show Continuous (fun t : ℝ => exp (-B*t)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  unfold mass
  calc
    _ = ∫⁻ t in Ici (0:ℝ), (Icc 0 (T/B)).indicator (fun u => ENNReal.ofReal (exp (-B*u))) t := by
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Icc 0 (T/B)
      · rw [cutoff,indicator_of_mem ht,indicator_of_mem ht]
        exact cancel ht.1
      · simp [cutoff,ht]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (show Icc 0 (T/B) ⊆ Ici 0 from fun _ h => h.1),
        ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => (exp_pos _).le),
        ← Paper3.PoissonWindow.intensity hB T,intervalIntegral.integral_of_le (div_nonneg hT hB.le),
        integral_Icc_eq_integral_Ioc]

#print axioms allTime_meas
#print axioms cutoff_meas
#print axioms allTime_mem
#print axioms cutoff_mem
#print axioms cancel
#print axioms allTime_mass
#print axioms cutoff_mass
end Paper3.PoissonBudget
end
