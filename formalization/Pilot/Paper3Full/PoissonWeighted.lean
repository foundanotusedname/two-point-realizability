import Pilot.Paper3Full.PoissonDeletion

/-! The single and double insertion integrals with arbitrary measurable
window weights. The pair weight can include the direct interaction. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonSweep
variable {E : Type} [MeasurableSpace E] [Nonempty E] (ν : Measure E) [SigmaFinite ν]

theorem integrated_product {g : E → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Set.Icc 0 1) (hi : Integrable (fun x => 1 - g x) ν) (c : ℝ≥0∞) :
    (∫⁻ ω, c * ENNReal.ofReal (tableProduct g ω) ∂processLaw ν) =
      c * ENNReal.ofReal (Real.exp (-(∫ x, 1 - g x ∂ν))) := by
  have hm := tableProduct_meas hg
  have hint := PoissonWindow.int_probability (processLaw ν) hm (tableProduct_mem hb)
  rw [lintegral_const_mul _ hm.ennreal_ofReal,← product_functional ν hg hb hi,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (tableProduct_mem hb ω).1)]

theorem weighted_one {g : E → E → ℝ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ a x, g a x ∈ Set.Icc 0 1) (hi : ∀ a, Integrable (fun x => 1 - g a x) ν)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ ω, sweep (fun a τ => w a * ENNReal.ofReal (tableProduct (g a) τ)) ω ∂processLaw ν) =
      ∫⁻ a, w a * ENNReal.ofReal (Real.exp (-(∫ x, 1 - g a x ∂ν))) ∂ν := by
  have hm : Measurable (fun p : E × Table E => w p.1 * ENNReal.ofReal (tableProduct (g p.1) p.2)) :=
    (hw.comp measurable_fst).mul (product_parameter hg).ennreal_ofReal
  refine (insertion ν (F:=fun a τ => w a * ENNReal.ofReal (tableProduct (g a) τ)) hm).trans ?_
  apply lintegral_congr
  intro a
  have ha : Measurable (g a) := hg.comp ((measurable_const (a:=a)).prodMk measurable_id)
  exact integrated_product ν ha (hb a) (hi a) (w a)

omit [Nonempty E] [SigmaFinite ν] in
theorem joint_deficit {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, f x ∈ Set.Icc 0 1) (bg : ∀ x, g x ∈ Set.Icc 0 1)
    (i₁ : Integrable (fun x => 1 - f x) ν) (i₂ : Integrable (fun x => 1 - g x) ν) :
    Integrable (fun x => 1 - f x * g x) ν := by
  apply (i₁.add i₂).mono' (measurable_const.sub (hf.mul hg)).aestronglyMeasurable
  filter_upwards with x
  change ‖1 - f x * g x‖ ≤ (1 - f x) + (1 - g x)
  have hu := (mul_le_of_le_one_right (bf x).1 (bg x).2).trans (bf x).2
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (bf x).2) (sub_nonneg.mpr (bg x).2)]

theorem weighted_two {g : E → E → ℝ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ a x, g a x ∈ Set.Icc 0 1) (hi : ∀ a, Integrable (fun x => 1 - g a x) ν)
    {w : E → E → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    (∫⁻ ω, sweep (fun a => sweep (fun b τ => w a b * ENNReal.ofReal
      (tableProduct (fun x => g a x * g b x) τ))) ω ∂processLaw ν) =
      ∫⁻ a, ∫⁻ b, w a b * ENNReal.ofReal (Real.exp (-(∫ x, 1 - g a x * g b x ∂ν))) ∂ν ∂ν := by
  let h := fun p : E × E => fun x => g p.1 x * g p.2 x
  have hh : Measurable (Function.uncurry h) :=
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have ht : Measurable (fun p : E × E × Table E => w p.1 p.2.1 * ENNReal.ofReal
      (tableProduct (h (p.1,p.2.1)) p.2.2)) := by
    have hp : Measurable (fun p : E × E × Table E => (p.1,p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact (hw.comp hp).mul ((product_parameter hh).comp (hp.prodMk
      (measurable_snd.comp measurable_snd))).ennreal_ofReal
  refine (insertion_two ν (F:=fun a b τ => w a b * ENNReal.ofReal (tableProduct (h (a,b)) τ)) ht).trans ?_
  apply lintegral_congr
  intro a
  apply lintegral_congr
  intro b
  have hm (t : E) : Measurable (g t) := hg.comp ((measurable_const (a:=t)).prodMk measurable_id)
  exact integrated_product ν ((hm a).mul (hm b)) (fun x =>
    ⟨mul_nonneg (hb a x).1 (hb b x).1,(mul_le_of_le_one_right (hb a x).1 (hb b x).2).trans (hb a x).2⟩)
    (joint_deficit ν (hm a) (hm b) (hb a) (hb b) (hi a) (hi b)) (w a b)

#print axioms integrated_product
#print axioms weighted_one
#print axioms joint_deficit
#print axioms weighted_two
end Paper3.PoissonSweep
end
