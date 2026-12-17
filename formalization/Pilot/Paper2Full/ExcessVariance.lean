import Pilot.Paper2Full.TestProduct
import Pilot.Paper2Full.ExcessTest

/-! The local test has strictly more variance than the Poisson field. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ α c C : ℝ} {g k f : Space d → ℝ}

theorem shot_variance_lower (h : IsPair P Z ρ g) (hf : Measurable f)
    (hi : Integrable f) (hj : Integrable (fun x => f x * f x)) (hn : ∀ x, 0 ≤ f x)
    (hc : 0 < c) (hl : ∀ x y, f x ≠ 0 → f y ≠ 0 → c ≤ g (x-y)) (hu : ∀ u, g u ≤ C) :
    Integrable (fun z => shot Z f z * shot Z f z) P ∧
      (∫ x, f x) * (∫ x, f x) * (ρ^2*c) + (∫ x, f x*f x) * ρ ≤
        ∫ z, shot Z f z * shot Z f z ∂P := by
  let F := fun x => ENNReal.ofReal (f x)
  have hm : Measurable F := hf.ennreal_ofReal
  let M := fun z => (∫⁻ x, F x ∂Z z) * (∫⁻ x, F x ∂Z z)
  have hM : Measurable M := ((Measure.measurable_lintegral hm).comp h.measurable).mul
    ((Measure.measurable_lintegral hm).comp h.measurable)
  have he : (fun z => shot Z f z * shot Z f z) = fun z => (M z).toReal :=
    funext fun _ => ENNReal.toReal_mul.symm
  have hp : ∀ x, 0 ≤ f x * f x := fun _ => mul_self_nonneg _
  have h1 : (∫⁻ x, F x) = ENNReal.ofReal (∫ x, f x) :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)).symm
  have h2 : (∫⁻ x, F x * F x) = ENNReal.ofReal (∫ x, f x*f x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hp)]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (hn x)).symm
  have hh := quadratic_mean h hm
  change (∫⁻ z, M z ∂P) = _ at hh
  rw [h2] at hh
  have hq := quadratic_mono (f:=F) (g:=g) (g':=fun _ => C) ρ (fun x y _ _ => hu (x-y))
  rw [quadratic_const _ _ hm,h1] at hq
  have hfin : (∫⁻ z, M z ∂P) ≠ ∞ := by
    rw [hh]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) hq, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  rw [he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hM.aemeasurable hfin,?_⟩
  rw [integral_toReal hM.aemeasurable (ae_lt_top hM hfin)]
  have hx (x) (hx : F x ≠ 0) : f x ≠ 0 := fun e => hx (by simp [F,e])
  have hb := quadratic_mono (f:=F) (g:=fun _ => c) (g':=g) ρ
    (fun x y h1 h2 => hl x y (hx _ h1) (hx _ h2))
  rw [quadratic_const _ _ hm,h1] at hb
  have ht := ENNReal.toReal_mono hfin ((add_le_add hb le_rfl).trans_eq hh.symm)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)] at ht
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (integral_nonneg hn),
    ENNReal.toReal_ofReal (integral_nonneg hp), ENNReal.toReal_ofReal h.intensity_nonneg,
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg ρ) hc.le)] using ht

theorem excess_variance (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hm : (∫ x, k x) = 1)
    (h : IsPair P Z ρ (fun x => 1+α*targetKernel k x)) :
    ∃ f : Space d → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      Integrable (fun z => shot Z f z * shot Z f z) P ∧
      ρ * (∫ x, f x * f x) < (∫ z, shot Z f z * shot Z f z ∂P) - (∫ z, shot Z f z ∂P)^2 := by
  obtain ⟨f,c,hf,hf',hn,hpos,hl,hlo⟩ := excess_test ha hs hc hm
  obtain ⟨C,_,hC⟩ := targetKernel_bounded hs hc
  have hu (x) : 1+α*targetKernel k x ≤ 1+α*C :=
    add_le_add_left (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x)) ha.le) _
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hf'
  have hj : Integrable (fun x => f x * f x) volume := (hf.mul hf).integrable_of_hasCompactSupport (hf'.mul_right (f':=f))
  obtain ⟨hi',hb⟩ := shot_variance_lower h hf.measurable hi hj hn (zero_lt_one.trans hl) hlo hu
  refine ⟨f,hf,hf',hn,hi',?_⟩
  rw [(shot_general h hf.measurable hi hn).2]
  have hgap := mul_pos (sq_pos_of_pos (mul_pos hr hpos)) (sub_pos.mpr hl)
  linarith only [hb,hgap]

#print axioms shot_variance_lower
#print axioms excess_variance
end Paper2.Rare
end
