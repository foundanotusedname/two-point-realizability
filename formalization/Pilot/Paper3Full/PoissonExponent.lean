import Pilot.Paper3Full.PoissonConditional
import Pilot.Paper3Full.PoissonTime

/-! Space-time formulas for the proposal sums after conditional averaging. -/
open MeasureTheory Paper3.PoissonPartition Paper3.PoissonSweep Paper3.PoissonTime Set
open scoped ENNReal Convolution
noncomputable section
namespace Paper3.PoissonExponent
variable {d : ℕ} {b : EuclideanSpace ℝ (Fin d) → ℝ}

def escape (b : EuclideanSpace ℝ (Fin d) → ℝ) (a w : SpaceTime d) := 1 - hazard b a w

theorem escape_meas (hm : Measurable b) : Measurable (Function.uncurry (escape b)) :=
  measurable_const.sub (hazard_measurable hm)

theorem escape_bounds (hb : ∀ z, b z ∈ Icc (0:ℝ) 1) (a w : SpaceTime d) :
    escape b a w ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (hazard_mem hb a w).2,sub_le_self _ (hazard_mem hb a w).1⟩

theorem escape_self (b : EuclideanSpace ℝ (Fin d) → ℝ) (a : SpaceTime d) : escape b a a = 1 := by
  simp [escape,hazard]

theorem escape_int (hi : Integrable b) (a : SpaceTime d) :
    Integrable (fun x => 1 - escape b a x) (intensity d) := by
  simp only [escape,sub_sub_cancel]
  exact hazard_integrable hi a

theorem direct (he : ∀ z, b (-z) = b z) (a c : SpaceTime d) (ht : a.2 ≠ c.2) :
    escape b a c * escape b c a = 1 - b (a.1 - c.1) := by
  have hh : b (c.1-a.1) = b (a.1-c.1) := by simpa only [neg_sub] using he (a.1-c.1)
  rcases lt_or_gt_of_ne ht with h | h
  · simp [escape,hazard,h,not_lt.mpr h.le,hh]
  · simp [escape,hazard,h,not_lt.mpr h.le]

theorem time_ae (d : ℕ) : ∀ᵐ a ∂intensity d, 0 ≤ a.2 := by
  rw [ae_iff,show {a : SpaceTime d | ¬ 0 ≤ a.2} = univ ×ˢ (Ici (0:ℝ))ᶜ by ext a; simp,
    intensity,Measure.prod_prod,Measure.restrict_apply measurableSet_Ici.compl,
    compl_inter_self,measure_empty,mul_zero]

theorem distinct_ae (a : SpaceTime d) : ∀ᵐ c ∂intensity d, a.2 ≠ c.2 := by
  rw [ae_iff,show {c : SpaceTime d | ¬ a.2 ≠ c.2} = univ ×ˢ {a.2} by ext c; simp [eq_comm],
    intensity,Measure.prod_prod,measure_singleton,mul_zero]

theorem one_exponent (hm : Measurable b) (hi : Integrable b) (hb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    {w : SpaceTime d → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ ω, sweep (fun a _ => w a * ENNReal.ofReal (tableProduct (escape b a) ω)) ω
      ∂processLaw (intensity d)) =
      ∫⁻ a, w a * ENNReal.ofReal (Real.exp (-(a.2 * ∫ z, b z))) ∂intensity d := by
  refine (full_first (intensity d) (escape_meas hm) (escape_bounds hb) (escape_self b)
    (escape_int hi) hw).trans ?_
  apply lintegral_congr_ae
  filter_upwards [time_ae d] with a ha
  simp only [escape,sub_sub_cancel,hazard_integral b a ha]

theorem pair_exponent (hm : Measurable b) (hi : Integrable b) (hb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (he : ∀ z, b (-z) = b z) {w : SpaceTime d → SpaceTime d → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) :
    (∫⁻ ω, sweep (fun a => sweep (fun c _ => w a c * ENNReal.ofReal
      (tableProduct (escape b a) ω * tableProduct (escape b c) ω))) ω ∂processLaw (intensity d)) =
    ∫⁻ a, ∫⁻ c, (w a c * ENNReal.ofReal (1 - b (a.1 - c.1))) * ENNReal.ofReal
      (Real.exp (-((a.2+c.2) * (∫ z, b z)) + min a.2 c.2 * (b ⋆ b) (a.1-c.1)))
        ∂intensity d ∂intensity d := by
  refine (full_second (intensity d) (escape_meas hm) (escape_bounds hb) (escape_self b)
    (escape_int hi) hw).trans ?_
  apply lintegral_congr_ae
  filter_upwards [time_ae d] with a ha
  apply lintegral_congr_ae
  filter_upwards [time_ae d,distinct_ae a] with c hc ht
  have h : (∫ x, 1 - escape b a x * escape b c x ∂intensity d) =
      (a.2+c.2) * (∫ z, b z) - min a.2 c.2 * (b ⋆ b) (a.1-c.1) :=
    jointHazard_integral hm hi hb he a c ha hc
  have algebra (r q : ℝ) : -(r-q) = -r+q := by ring
  rw [direct he a c ht,h,algebra]

#print axioms escape_meas
#print axioms escape_bounds
#print axioms escape_self
#print axioms escape_int
#print axioms direct
#print axioms time_ae
#print axioms distinct_ae
#print axioms one_exponent
#print axioms pair_exponent
end Paper3.PoissonExponent
end
