import Pilot.Paper2Full.CanonicalQuadratic

/-! The uniform variance estimate for every integrable test valued in [0,1]. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k f : Space d → ℝ}

theorem canonical_variance (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hf : Measurable f)
    (hi : Integrable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Integrable (fun z => shot Z f z * shot Z f z) P ∧
    (∫ z, shot Z f z * shot Z f z ∂P) - (∫ z, shot Z f z ∂P)^2 ≤ (ρ+ρ^2*α)*(∫ x, f x) := by
  let F := fun x => ENNReal.ofReal (f x)
  have hm : Measurable F := hf.ennreal_ofReal
  have hb : ∀ x, F x ≤ 1 := fun x => ENNReal.ofReal_le_one.mpr (h1 x)
  let X := fun z => (∫⁻ x, F x ∂Z z) * (∫⁻ x, F x ∂Z z)
  have hx : Measurable X := ((Measure.measurable_lintegral hm).comp h.measurable).mul
    ((Measure.measurable_lintegral hm).comp h.measurable)
  have he : (fun z => shot Z f z * shot Z f z) = fun z => (X z).toReal :=
    funext fun _ => ENNReal.toReal_mul.symm
  let m := ∫ x, f x
  have hm0 : 0 ≤ m := integral_nonneg h0
  have hr := h.intensity_nonneg
  have hf1 : (∫⁻ x, F x) = ENNReal.ofReal m :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)).symm
  have hf2 : (∫⁻ x, F x * F x) ≤ ∫⁻ x, F x := by
    apply lintegral_mono
    exact fun x => (mul_le_mul_left' (hb x) (F x)).trans_eq (mul_one _)
  have hle : (∫⁻ z, X z ∂P) ≤ ENNReal.ofReal (m*m*ρ^2 + m*(ρ^2*α) + m*ρ) := by
    unfold X
    rw [quadratic_mean h hm]
    refine (add_le_add (quadratic_upper ha hs hc hn hk hm hb ρ) (mul_le_mul_right' hf2 _)).trans_eq ?_
    rw [hf1,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (mul_nonneg hm0 hm0),
      ENNReal.ofReal_mul hm0,ENNReal.ofReal_mul hm0,ENNReal.ofReal_mul hm0]
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hx.aemeasurable hfin,?_⟩
  rw [integral_toReal hx.aemeasurable (ae_lt_top hx hfin),(shot_general h hf hi h0).2]
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  change _ - (ρ*m)^2 ≤ (ρ+ρ^2*α)*m
  linarith only [hu]

#print axioms canonical_variance
end Paper2.Canonical
end
