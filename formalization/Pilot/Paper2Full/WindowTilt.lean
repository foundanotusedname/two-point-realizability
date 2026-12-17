import Pilot.Paper2Full.BoltzmannCampbell
import Pilot.Paper2Full.ShotProduct

/-! Testing a Gibbs update against a damped linear statistic. -/
open MeasureTheory Set Paper3.PoissonMarked Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {p q : Space d → Space d → ℝ≥0∞} {P : Measure Ω} [SFinite P]
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {z : ℝ≥0∞}
  {f : Space d → ℝ}

def total (f : Space d → ℝ) (ξ : Measure (Space d)) := ∫⁻ x, ENNReal.ofReal (f x) ∂ξ

def tilt (f : Space d → ℝ) (t : ℝ) (ξ : Measure (Space d)) :=
  ENNReal.ofReal (exp (-(t * (total f ξ).toReal)))

theorem total_finite (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ a, 0 ≤ f a)
    {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ) : total f ξ ≠ ∞ := by
  have hi : Integrable f ξ := hf.integrable_of_hasCompactSupport hc
  unfold total
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact ENNReal.ofReal_ne_top

theorem tilt_add (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ a, 0 ≤ f a)
    {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ) (a : Space d) (t : ℝ) :
    tilt f t (ξ + Measure.dirac a) = ENNReal.ofReal (exp (-(t*f a))) * tilt f t ξ := by
  have he : total f (ξ + Measure.dirac a) = total f ξ + ENNReal.ofReal (f a) := by
    simp only [total,lintegral_add_measure,lintegral_dirac]
  unfold tilt
  rw [he,ENNReal.toReal_add (total_finite hf hc hn hl) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hn a),add_comm,mul_add,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem tilt_test (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hs : MeasurableSet s) (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a)
    (hd : Resamples P Z s (volume.restrict s) z (field p q) (interaction p q))
    (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ a, 0 ≤ f a)
    (hfs : ∀ a ∉ s, f a = 0) (t : ℝ) :
    (∫⁻ ω, total f (Z ω) * tilt f t (Z ω) ∂P) =
    ∫⁻ a in s, (ENNReal.ofReal (f a) * ENNReal.ofReal (exp (-(t*f a)))) *
      ∫⁻ ω, tilt f t (Z ω) * (z * field p q (Z ω) a) ∂P := by
  let G (a : Space d) (ξ : Measure (Space d)) := ENNReal.ofReal (f a) * tilt f t ξ
  have hm : Measurable (total f) := Measure.measurable_lintegral hf.measurable.ennreal_ofReal
  have ht : Measurable (tilt f t) := (measurable_const.mul hm.ennreal_toReal).neg.exp.ennreal_ofReal
  have hg : Measurable (Function.uncurry G) :=
    (hf.measurable.ennreal_ofReal.comp measurable_fst).mul (ht.comp measurable_snd)
  have hg0 : ∀ a ∉ s, ∀ ξ, G a ξ = 0 := by
    intro a ha ξ
    simp [G,hfs a ha]
  refine Eq.trans ?_ ((boltzmann_campbell hz hl hs hp hq hsp hsq hd hg hg0).trans ?_)
  · apply lintegral_congr
    intro ω
    exact (lintegral_mul_const _ hf.measurable.ennreal_ofReal).symm
  · apply lintegral_congr
    intro a
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_congr_ae
    filter_upwards [hl] with ω hω
    unfold G
    rw [tilt_add hf hc hn hω]
    ac_rfl

#print axioms total_finite
#print axioms tilt_add
#print axioms tilt_test
end Paper2.WindowGNZ
end
