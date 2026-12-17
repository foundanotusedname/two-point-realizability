import Pilot.Paper2Full.LimitMoments
import Pilot.Paper2Full.TestProduct

open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal
noncomputable section
namespace Paper2.Limit
set_option maxHeartbeats 900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ} {f : Space d → ℝ≥0∞}

theorem limit_quadratic_mean (h : LimitTests P Z ρ g) (hf : Measurable f) :
    (∫⁻ z, (∫⁻ x, f x ∂Z z) * (∫⁻ x, f x ∂Z z) ∂P) =
      quadratic ρ g f + (∫⁻ x, f x * f x) * ENNReal.ofReal ρ := by
  have hw : Measurable (Function.uncurry (fun x y => f x * f y)) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  obtain ⟨hm,he⟩ := h.second _ hw
  calc
    _ = ∫⁻ z, factorialTwo (Z z) (fun x y => f x * f y) + (∫⁻ x, f x * f x ∂Z z) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [h.simple] with z hz
      obtain ⟨S,hs,ez⟩ := hz
      exact product_split hs ez hf hf
    _ = _ := by rw [lintegral_add_left' hm,he,first_test h.measurable h.first (hf.mul hf)]; rfl

theorem limit_shot_general (h : LimitTests P Z ρ g) {p : Space d → ℝ}
    (hp : Measurable p) (hi : Integrable p) (hn : ∀ x, 0 ≤ p x) :
    Integrable (shot Z p) P ∧ (∫ z, shot Z p z ∂P) = ρ * ∫ x, p x := by
  have hm := hp.ennreal_ofReal
  have hz := (Measure.measurable_lintegral hm).comp h.measurable
  rw [mul_comm ρ]
  refine real_mean hz.aemeasurable (mul_nonneg (integral_nonneg hn) h.intensity_nonneg) ?_
  rw [first_test h.measurable h.first hm,ENNReal.ofReal_mul (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]

#print axioms limit_quadratic_mean
#print axioms limit_shot_general
end Paper2.Limit
end
