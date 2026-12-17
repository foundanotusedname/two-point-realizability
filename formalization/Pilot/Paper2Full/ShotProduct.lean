import Pilot.Paper2Full.CrossMoment
import Pilot.Paper2Full.RepulsiveRealization

/-! Ordinary second moments of the random integrals of a simple process. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 1000000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure (Space d)} {b : ℝ}
variable {f g : Space d → ℝ≥0∞}

theorem product_split {μ : Measure (Space d)} {S : Set (Space d)} (hs : S.Countable)
    (he : μ = Measure.count.restrict S) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) =
      factorialTwo μ (fun x y => f x * g y) + ∫⁻ x, f x * g x ∂μ := by
  have hmass : ∀ᵐ x ∂μ, μ {x} = 1 := by
    rw [he]
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hx), Measure.count_singleton]
  unfold factorialTwo
  rw [← lintegral_add_right _ (hf.mul hg), ← lintegral_mul_const _ hf]
  apply lintegral_congr_ae
  filter_upwards [hmass] with x hx
  have hm : Measurable (({x} : Set (Space d)).indicator (fun _ => f x * g x)) :=
    measurable_const.indicator (measurableSet_singleton _)
  have hd : (∫⁻ y, ({x} : Set (Space d)).indicator (fun _ => f x * g x) y ∂μ) = f x * g x := by
    rw [lintegral_indicator (measurableSet_singleton _),setLIntegral_const,hx,mul_one]
  rw [← lintegral_const_mul _ hg, ← hd, ← lintegral_add_right _ hm]
  apply lintegral_congr
  intro y
  by_cases hxy : x = y
  · subst y
    simp
  · simp [hxy,Ne.symm hxy]

theorem product_mean (h : IsPair P Z b (fun _ => 1)) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, (∫⁻ x, f x ∂Z z) * (∫⁻ y, g y ∂Z z) ∂P) =
      (∫⁻ x, f x) * (∫⁻ y, g y) * ENNReal.ofReal (b^2) +
        (∫⁻ x, f x * g x) * ENNReal.ofReal b := by
  have hw : Measurable (Function.uncurry (fun x y => f x * g y)) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  obtain ⟨hm,he⟩ := h.second _ hw
  calc
    _ = ∫⁻ z, factorialTwo (Z z) (fun x y => f x * g y) + (∫⁻ x, f x * g x ∂Z z) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [h.simple] with z hz
      obtain ⟨S,hs,ez⟩ := hz
      exact product_split hs ez hf hg
    _ = _ := by
      rw [lintegral_add_left' hm,he,first_test h.measurable h.first (hf.mul hg)]
      simp only [mul_one]
      congr 1
      rw [← lintegral_mul_const _ hf, ← lintegral_mul_const _ (hf.mul measurable_const)]
      apply lintegral_congr
      intro x
      rw [lintegral_mul_const _ (measurable_const.mul hg), lintegral_const_mul _ hg]

/-- Recover the ordinary real expectation and integrability together. -/
theorem real_mean {F : Ω → ℝ≥0∞} {c : ℝ} (hm : AEMeasurable F P)
    (hc : 0 ≤ c) (he : (∫⁻ z, F z ∂P) = ENNReal.ofReal c) :
    Integrable (fun z => (F z).toReal) P ∧ (∫ z, (F z).toReal ∂P) = c := by
  have hf : (∫⁻ z, F z ∂P) ≠ ∞ := by rw [he]; exact ENNReal.ofReal_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hf,?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hf), he, ENNReal.toReal_ofReal hc]

def shot (Z : Ω → Measure (Space d)) (f : Space d → ℝ) (z : Ω) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (f x) ∂Z z).toReal

theorem shot_mean (h : IsPair P Z b (fun _ => 1)) {p : Space d → ℝ}
    (hp : Measurable p) (hi : Integrable p) (hn : ∀ x, 0 ≤ p x) :
    Integrable (shot Z p) P ∧ (∫ z, shot Z p z ∂P) = (∫ x, p x) * b := by
  have hm := hp.ennreal_ofReal
  have hz : Measurable (fun z => ∫⁻ x, ENNReal.ofReal (p x) ∂Z z) :=
    (Measure.measurable_lintegral hm).comp h.measurable
  refine real_mean hz.aemeasurable (mul_nonneg (integral_nonneg hn) h.intensity_nonneg) ?_
  rw [first_test h.measurable h.first hm,ENNReal.ofReal_mul (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]

theorem shot_pair (h : IsPair P Z b (fun _ => 1)) {p q : Space d → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hi : Integrable p) (hj : Integrable q)
    (hn : ∀ x, 0 ≤ p x) (ho : ∀ x, 0 ≤ q x) (hi2 : Integrable (fun x => p x * q x)) :
    Integrable (fun z => shot Z p z * shot Z q z) P ∧
    (∫ z, shot Z p z * shot Z q z ∂P) = (∫ x, p x) * (∫ x, q x) * b^2 + (∫ x, p x * q x) * b := by
  let F := fun z => (∫⁻ x, ENNReal.ofReal (p x) ∂Z z) * (∫⁻ x, ENNReal.ofReal (q x) ∂Z z)
  have hm : Measurable F := ((Measure.measurable_lintegral hp.ennreal_ofReal).comp h.measurable).mul
    ((Measure.measurable_lintegral hq.ennreal_ofReal).comp h.measurable)
  have he : (fun z => shot Z p z * shot Z q z) = (fun z => (F z).toReal) := by
    funext z
    exact (ENNReal.toReal_mul).symm
  have hpq : ∀ x, 0 ≤ p x * q x := fun x => mul_nonneg (hn x) (ho x)
  have h1 : 0 ≤ (∫ x, p x) * (∫ x, q x) := mul_nonneg (integral_nonneg hn) (integral_nonneg ho)
  have h2 : 0 ≤ ∫ x, p x * q x := integral_nonneg hpq
  have h3 := mul_nonneg h1 (sq_nonneg b)
  have h4 := mul_nonneg h2 h.intensity_nonneg
  rw [he]
  refine real_mean hm.aemeasurable (add_nonneg h3 h4) ?_
  unfold F
  rw [product_mean h hp.ennreal_ofReal hq.ennreal_ofReal, ENNReal.ofReal_add h3 h4,
    ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ ho),
    ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ hpq)]
  simp_rw [ENNReal.ofReal_mul (hn _)]

#print axioms product_split
#print axioms product_mean
#print axioms real_mean
#print axioms shot
#print axioms shot_mean
#print axioms shot_pair
end Paper2.Rare
end
