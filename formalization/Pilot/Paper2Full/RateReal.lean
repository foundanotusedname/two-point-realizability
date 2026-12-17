import Pilot.Paper2Full.GibbsFiniteParts
import Pilot.Paper2Full.ShotProduct

/-! Convert the moment identities in the extended nonnegative reals into
real integrable random variables, preserving the same insertion field. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {p q : Space d → ℝ≥0∞} {ρ z : ℝ} {g : Space d → ℝ}

def energySum (p : Space d → ℝ≥0∞) (a : Space d) (ξ : Measure (Space d)) :=
  ∫⁻ y, p (a-y) ∂ξ

def rate (p q : Space d → ℝ≥0∞) (z : ℝ) (a : Space d) (ξ : Measure (Space d)) :=
  ENNReal.ofReal z * field (diff p) (diff q) ξ a

theorem energySum_meas (hp : Measurable p) (a : Space d) : Measurable (energySum p a) :=
  Measure.measurable_lintegral (hp.comp (measurable_const.sub measurable_id))

theorem rate_meas (hp : Measurable p) (hq : Measurable q) (z : ℝ) (a : Space d) :
    Measurable (rate p q z a) :=
  measurable_const.mul (factor_meas.comp ((energySum_meas hp a).prodMk (energySum_meas hq a)))

theorem rate_exp (hz : 0 ≤ z) {a : Space d} {ξ : Measure (Space d)}
    (ha : energySum p a ξ ≠ ∞) (hb : energySum q a ξ ≠ ∞) :
    (rate p q z a ξ).toReal = z * exp (-((energySum p a ξ).toReal - (energySum q a ξ).toReal)) := by
  change (ENNReal.ofReal z * factor (energySum p a ξ) (energySum q a ξ)).toReal = _
  simp only [factor,ha,hb,false_or,if_false,ENNReal.toReal_mul,ENNReal.toReal_ofReal hz,
    ENNReal.toReal_ofReal (exp_pos _).le,neg_sub]

theorem real_moments {A B L : Ω → ℝ≥0∞} (ha : Measurable A) (hb : Measurable B)
    (hl : Measurable L) (hz : 0 ≤ z) (he : ∀ ω, L ω = ENNReal.ofReal z * factor (A ω) (B ω))
    (hA : (∫⁻ ω, A ω ∂P) ≠ ∞) (hB : (∫⁻ ω, B ω ∂P) ≠ ∞)
    (hL : (∫⁻ ω, L ω ∂P) ≠ ∞) (hLA : (∫⁻ ω, L ω * A ω ∂P) ≠ ∞)
    (hLB : (∫⁻ ω, L ω * B ω ∂P) ≠ ∞) :
    let l := fun ω => (L ω).toReal
    let H := fun ω => (A ω).toReal - (B ω).toReal
    (∀ᵐ ω ∂P, l ω = z * exp (-H ω)) ∧ Integrable l P ∧ Integrable H P ∧
    Integrable (fun ω => l ω * H ω) P ∧
    (∫ ω, l ω ∂P) = (∫⁻ ω, L ω ∂P).toReal ∧
    (∫ ω, H ω ∂P) = (∫⁻ ω, A ω ∂P).toReal - (∫⁻ ω, B ω ∂P).toReal ∧
    (∫ ω, l ω * H ω ∂P) = (∫⁻ ω, L ω * A ω ∂P).toReal - (∫⁻ ω, L ω * B ω ∂P).toReal := by
  have hi := integrable_toReal_of_lintegral_ne_top ha.aemeasurable hA
  have hj := integrable_toReal_of_lintegral_ne_top hb.aemeasurable hB
  have hk := integrable_toReal_of_lintegral_ne_top (hl.mul ha).aemeasurable hLA
  have hm := integrable_toReal_of_lintegral_ne_top (hl.mul hb).aemeasurable hLB
  have hprod : (fun ω => (L ω).toReal * ((A ω).toReal - (B ω).toReal)) =
      fun ω => (L ω * A ω).toReal - (L ω * B ω).toReal := by
    funext ω
    rw [mul_sub,ENNReal.toReal_mul,ENNReal.toReal_mul]
  refine ⟨?_,integrable_toReal_of_lintegral_ne_top hl.aemeasurable hL,hi.sub hj,?_,
    integral_toReal hl.aemeasurable (ae_lt_top' hl.aemeasurable hL),?_,?_⟩
  · filter_upwards [ae_lt_top' ha.aemeasurable hA,ae_lt_top' hb.aemeasurable hB] with ω h1 h2
    simp only [he,factor,h1.ne,h2.ne,false_or,if_false,ENNReal.toReal_mul,ENNReal.toReal_ofReal hz,
      ENNReal.toReal_ofReal (exp_pos _).le,neg_sub]
  · rw [hprod]
    exact hk.sub hm
  · rw [integral_sub hi hj,integral_toReal ha.aemeasurable (ae_lt_top' ha.aemeasurable hA),
      integral_toReal hb.aemeasurable (ae_lt_top' hb.aemeasurable hB)]
  · rw [hprod,integral_sub hk hm,
      integral_toReal (hl.mul ha).aemeasurable (ae_lt_top' (hl.mul ha).aemeasurable hLA),
      integral_toReal (hl.mul hb).aemeasurable (ae_lt_top' (hl.mul hb).aemeasurable hLB)]

#print axioms energySum_meas
#print axioms rate_meas
#print axioms rate_exp
#print axioms real_moments
end Paper2.WindowGNZ
end
