import Pilot.Paper3Full.PoissonPartition

/-! Space-time blocker intensity for one or two insertions, on the actual
Lebesgue intensity restricted to nonnegative times. -/
open MeasureTheory Set Paper3.PoissonPartition
open scoped ENNReal Convolution
noncomputable section
namespace Paper3.PoissonTime
variable {d : ℕ} {b : EuclideanSpace ℝ (Fin d) → ℝ}

def hazard (b : EuclideanSpace ℝ (Fin d) → ℝ) (a w : SpaceTime d) : ℝ :=
  if w.2 < a.2 then b (a.1 - w.1) else 0

theorem hazard_measurable (hb : Measurable b) : Measurable (Function.uncurry (hazard b)) := by
  exact Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_snd)
    (measurable_snd.comp measurable_fst)) (hb.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))) measurable_const

theorem hazard_mem (hb : ∀ z, b z ∈ Icc (0:ℝ) 1) (a w : SpaceTime d) :
    hazard b a w ∈ Icc (0:ℝ) 1 := by
  unfold hazard
  split
  · exact hb _
  · exact ⟨le_rfl,zero_le_one⟩

def gate (t : ℝ) := (Iio t).indicator (fun _ => (1 : ℝ))

theorem gate_integrable (t : ℝ) : Integrable (gate t) (volume.restrict (Ici (0:ℝ))) := by
  rw [gate,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,
    show Iio t ∩ Ici 0 = Ico 0 t by ext x; simp [and_comm]]
  apply integrableOn_const.mpr
  right
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

theorem gate_integral {t : ℝ} (ht : 0 ≤ t) : (∫ u in Ici (0:ℝ), gate t u) = t := by
  have h : (∫ u in Ici (0:ℝ), gate t u) = (volume.restrict (Ici (0:ℝ))).real (Iio t) :=
    integral_indicator_one measurableSet_Iio
  rw [h,Measure.real,
    Measure.restrict_apply measurableSet_Iio,
    show Iio t ∩ Ici 0 = Ico 0 t by ext x; simp [and_comm],
    Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal ht]

theorem hazard_eq (b : EuclideanSpace ℝ (Fin d) → ℝ) (a : SpaceTime d) :
    hazard b a = fun w => b (a.1 - w.1) * gate a.2 w.2 := by
  funext w
  by_cases h : w.2 < a.2 <;> simp [hazard,gate,h]

theorem hazard_integrable (hi : Integrable b) (a : SpaceTime d) :
    Integrable (hazard b a) (intensity d) := by
  rw [hazard_eq,intensity]
  exact (hi.comp_sub_left a.1).mul_prod (gate_integrable a.2)

theorem hazard_integral (b : EuclideanSpace ℝ (Fin d) → ℝ) (a : SpaceTime d) (ha : 0 ≤ a.2) :
    (∫ w, hazard b a w ∂intensity d) = a.2 * ∫ z, b z := by
  rw [hazard_eq,intensity]
  refine (integral_prod_mul (μ:=volume) (ν:=volume.restrict (Ici (0:ℝ)))
    (fun z : EuclideanSpace ℝ (Fin d) => b (a.1-z)) (gate a.2)).trans ?_
  rw [gate_integral ha,integral_sub_left_eq_self b volume a.1,mul_comm]

theorem hazard_mul_eq (b : EuclideanSpace ℝ (Fin d) → ℝ) (a c : SpaceTime d) :
    (fun w => hazard b a w * hazard b c w) =
      fun w => (b (a.1-w.1) * b (c.1-w.1)) * gate (min a.2 c.2) w.2 := by
  funext w
  by_cases h : w.2 < a.2 <;> by_cases k : w.2 < c.2 <;>
    simp [hazard,gate,lt_min_iff,h,k]

theorem hazard_mul_measurable (hm : Measurable b) :
    Measurable (fun p : SpaceTime d × SpaceTime d × SpaceTime d =>
      hazard b p.1 p.2.2 * hazard b p.2.1 p.2.2) :=
  ((hazard_measurable hm).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
    ((hazard_measurable hm).comp measurable_snd)

theorem hazard_mul_integrable (hm : Measurable b) (hi : Integrable b)
    (hb : ∀ z, b z ∈ Icc (0:ℝ) 1) (a c : SpaceTime d) :
    Integrable (fun w => hazard b a w * hazard b c w) (intensity d) := by
  have hm' : Measurable (fun w => hazard b a w * hazard b c w) :=
    (hazard_mul_measurable hm).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (hazard_integrable hi a).mono' hm'.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hazard_mem hb a w).1 (hazard_mem hb c w).1)]
  exact mul_le_of_le_one_right (hazard_mem hb a w).1 (hazard_mem hb c w).2

theorem hazard_mul_integral (b : EuclideanSpace ℝ (Fin d) → ℝ) (a c : SpaceTime d)
    (ha : 0 ≤ a.2) (hc : 0 ≤ c.2) :
    (∫ w, hazard b a w * hazard b c w ∂intensity d) =
      min a.2 c.2 * ∫ z, b (a.1-z) * b (c.1-z) := by
  rw [hazard_mul_eq,intensity]
  refine (integral_prod_mul (μ:=volume) (ν:=volume.restrict (Ici (0:ℝ)))
    (fun z : EuclideanSpace ℝ (Fin d) => b (a.1-z) * b (c.1-z)) (gate (min a.2 c.2))).trans ?_
  rw [gate_integral (le_min ha hc),mul_comm]

theorem spatial_convolution (he : ∀ z, b (-z) = b z) (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, b (x-z) * b (y-z)) = (b ⋆ b) (x-y) := by
  change (∫ z, b (x-z) * b (y-z)) = ∫ z, b z * b (x-y-z)
  rw [← integral_sub_left_eq_self (fun z => b z * b (x-y-z)) volume x]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change b (x-z) * b (y-z) = b (x-z) * b (x-y-(x-z))
  rw [show x-y-(x-z) = -(y-z) by abel,he]

theorem hazard_mul_convolution (he : ∀ z, b (-z) = b z) (a c : SpaceTime d)
    (ha : 0 ≤ a.2) (hc : 0 ≤ c.2) :
    (∫ w, hazard b a w * hazard b c w ∂intensity d) = min a.2 c.2 * (b ⋆ b) (a.1-c.1) := by
  rw [hazard_mul_integral b a c ha hc,spatial_convolution he]

/-- Conditional probability that the third proposal blocks at least one insertion. -/
def jointHazard (b : EuclideanSpace ℝ (Fin d) → ℝ) (a c w : SpaceTime d) : ℝ :=
  1 - (1 - hazard b a w) * (1 - hazard b c w)

theorem jointHazard_measurable (hm : Measurable b) :
    Measurable (fun p : SpaceTime d × SpaceTime d × SpaceTime d => jointHazard b p.1 p.2.1 p.2.2) :=
  measurable_const.sub ((measurable_const.sub ((hazard_measurable hm).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul
    (measurable_const.sub ((hazard_measurable hm).comp measurable_snd)))

theorem jointHazard_mem (hb : ∀ z, b z ∈ Icc (0:ℝ) 1) (a c w : SpaceTime d) :
    jointHazard b a c w ∈ Icc (0:ℝ) 1 := by
  have ha := hazard_mem hb a w
  have hc := hazard_mem hb c w
  exact ⟨sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ ha.1) (sub_nonneg.mpr hc.2)
    (sub_le_self _ hc.1)),sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hc.2))⟩

theorem jointHazard_eq (b : EuclideanSpace ℝ (Fin d) → ℝ) (a c : SpaceTime d) :
    jointHazard b a c = fun w => hazard b a w + hazard b c w - hazard b a w * hazard b c w := by
  funext w
  unfold jointHazard
  ring

theorem jointHazard_integrable (hm : Measurable b) (hi : Integrable b)
    (hb : ∀ z, b z ∈ Icc (0:ℝ) 1) (a c : SpaceTime d) :
    Integrable (jointHazard b a c) (intensity d) := by
  rw [jointHazard_eq]
  exact ((hazard_integrable hi a).add (hazard_integrable hi c)).sub
    (hazard_mul_integrable hm hi hb a c)

theorem jointHazard_integral (hm : Measurable b) (hi : Integrable b)
    (hb : ∀ z, b z ∈ Icc (0:ℝ) 1) (he : ∀ z, b (-z) = b z) (a c : SpaceTime d)
    (ha : 0 ≤ a.2) (hc : 0 ≤ c.2) :
    (∫ w, jointHazard b a c w ∂intensity d) =
      (a.2+c.2) * (∫ z, b z) - min a.2 c.2 * (b ⋆ b) (a.1-c.1) := by
  have ia := hazard_integrable hi a
  have ic := hazard_integrable hi c
  rw [jointHazard_eq]
  refine (integral_sub (ia.add ic) (hazard_mul_integrable hm hi hb a c)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ia ic,hazard_integral b a ha,hazard_integral b c hc,
    hazard_mul_convolution he a c ha hc,add_mul]

#print axioms hazard
#print axioms hazard_measurable
#print axioms hazard_mem
#print axioms gate
#print axioms gate_integrable
#print axioms gate_integral
#print axioms hazard_eq
#print axioms hazard_integrable
#print axioms hazard_integral
#print axioms hazard_mul_eq
#print axioms hazard_mul_measurable
#print axioms hazard_mul_integrable
#print axioms hazard_mul_integral
#print axioms spatial_convolution
#print axioms hazard_mul_convolution
#print axioms jointHazard
#print axioms jointHazard_measurable
#print axioms jointHazard_mem
#print axioms jointHazard_eq
#print axioms jointHazard_integrable
#print axioms jointHazard_integral
end Paper3.PoissonTime
end
