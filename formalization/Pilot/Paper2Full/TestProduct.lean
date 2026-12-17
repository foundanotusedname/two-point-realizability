import Pilot.Paper2Full.ShotProduct

/-! Bounding the second moment of a nonnegative test by constants valid
only on the Cartesian square of its support. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ : ℝ} {g : Space d → ℝ} {f : Space d → ℝ≥0∞}

def quadratic (ρ : ℝ) (g : Space d → ℝ) (f : Space d → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ y, f x * f y * ENNReal.ofReal (ρ^2*g (x-y))

theorem quadratic_const (ρ c : ℝ) (hf : Measurable f) :
    quadratic ρ (fun _ => c) f = (∫⁻ x, f x) * (∫⁻ x, f x) * ENNReal.ofReal (ρ^2*c) := by
  unfold quadratic
  rw [← lintegral_mul_const _ hf, ← lintegral_mul_const _ (hf.mul measurable_const)]
  apply lintegral_congr
  intro x
  rw [lintegral_mul_const _ (measurable_const.mul hf),lintegral_const_mul _ hf]

theorem quadratic_mono {g' : Space d → ℝ} (ρ : ℝ)
    (h : ∀ x y, f x ≠ 0 → f y ≠ 0 → g (x-y) ≤ g' (x-y)) :
    quadratic ρ g f ≤ quadratic ρ g' f := by
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : f y = 0
  · simp [hy]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (h x y hx hy) (sq_nonneg ρ))) _

theorem quadratic_mean (h : IsPair P Z ρ g) (hf : Measurable f) :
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

theorem shot_general (h : IsPair P Z ρ g) {p : Space d → ℝ}
    (hp : Measurable p) (hi : Integrable p) (hn : ∀ x, 0 ≤ p x) :
    Integrable (shot Z p) P ∧ (∫ z, shot Z p z ∂P) = ρ * ∫ x, p x := by
  have hm := hp.ennreal_ofReal
  have hz := (Measure.measurable_lintegral hm).comp h.measurable
  rw [mul_comm ρ]
  refine real_mean hz.aemeasurable (mul_nonneg (integral_nonneg hn) h.intensity_nonneg) ?_
  rw [first_test h.measurable h.first hm,ENNReal.ofReal_mul (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]

#print axioms quadratic
#print axioms quadratic_const
#print axioms quadratic_mono
#print axioms quadratic_mean
#print axioms shot_general
end Paper2.Rare
end
