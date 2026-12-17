import Pilot.Paper2Full.JensenWeight
import Pilot.Paper2Full.CanonicalDeleteLaw

/-! Jensen's inequality on a single count stratum. Only the normalizer at
this count is assumed finite. The density comparison is made on ordered
tuples, prior to the pushforward to configurations. -/
open MeasureTheory Set Real Paper2.FiniteGNZ Paper2.WindowGNZ Paper2.Insertion
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1700000
variable {E : Type} [MeasurableSpace E] {μ ν : Measure E}
  [IsFiniteMeasure μ] [IsProbabilityMeasure ν] {C : ℝ}
  {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞}

theorem count_domination (hd : ν ≤ ENNReal.ofReal C • μ)
    (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (n : ℕ) :
    countZ ν u K n ≤ ENNReal.ofReal C ^ n * countZ μ u K n := by
  have h := lintegral_mono' (particles_domination μ ν _ ENNReal.ofReal_ne_top hd n)
    (le_refl (fun x : Fin n → E => weight u K x))
  rw [lintegral_smul_measure,smul_eq_mul] at h
  exact h

theorem jensen_count (hc : 0 < C) (hd : ν ≤ ENNReal.ofReal C • μ)
    {V : E × E → ℝ} {H : E → ℝ}
    (hs : ∀ a b, V (a,b) = V (b,a)) (hv : Integrable V (ν.prod ν)) (hh : Integrable H ν)
    (hu : ∀ᵐ x ∂ν, u x = ENNReal.ofReal (exp (-H x)))
    (hp : ∀ᵐ y ∂ν.prod ν, K y.1 y.2 = ENNReal.ofReal (exp (-V y)))
    (n : ℕ) (ht : countZ μ u K n ≠ ∞) :
    exp (-((n:ℝ)*(n-1)/2 * (∫ y, V y ∂ν.prod ν) + n*(∫ x, H x ∂ν))) ≤
      C^n * (countZ μ u K n).toReal := by
  have hb := count_domination hd u K n
  have hf : ENNReal.ofReal C ^ n * countZ μ u K n ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ht
  let F := fun x : Fin n → E => exp (-energy V H x)
  obtain ⟨hi,he⟩ := energy_mean ν V H hv hh n
  have hm : AEStronglyMeasurable F (particles ν n) :=
    Real.continuous_exp.comp_aestronglyMeasurable hi.neg.aestronglyMeasurable
  have hw : countZ ν u K n = ∫⁻ x, ENNReal.ofReal (F x) ∂particles ν n :=
    lintegral_congr_ae (weight_exp_ae hs hu hp n)
  have hne := ne_top_of_le_ne_top hf hb
  rw [hw] at hne
  have hpos : ∀ᵐ x ∂particles ν n, 0 ≤ F x := ae_of_all _ fun _ => (exp_pos _).le
  have hi' : Integrable F (particles ν n) :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal hpos).mpr hne.lt_top⟩
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hi.neg hi'
  change exp (∫ x, -energy V H x ∂particles ν n) ≤ (∫ x, F x ∂particles ν n) at hj
  rw [integral_neg,he,integral_eq_lintegral_of_nonneg_ae hpos hm,← hw] at hj
  have hreal := ENNReal.toReal_mono hf hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hc.le] at hreal
  exact hj.trans hreal

#print axioms count_domination
#print axioms jensen_count
end Paper2.Canonical
end
