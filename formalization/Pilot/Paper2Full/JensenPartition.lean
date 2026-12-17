import Pilot.Paper2Full.JensenWeight

/-! Pass to the bounded trial density before taking real parts. The activity
changes by the reciprocal of the density bound. Normalizability gives both
the real series and the required integrability at each particle number. -/
open MeasureTheory Real Paper2.FiniteGNZ Paper2.Insertion
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1000000
variable {E : Type} [MeasurableSpace E] {μ ν : Measure E}
  [IsFiniteMeasure μ] [IsProbabilityMeasure ν] {C z : ℝ}
  {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞}

theorem trial_partition_le (hc : 0 < C) (hz : 0 < z) (hd : ν ≤ ENNReal.ofReal C • μ)
    (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) :
    partition ν (ENNReal.ofReal (z/C)) u K ≤ partition μ (ENNReal.ofReal z) u K := by
  unfold partition
  apply ENNReal.tsum_le_tsum
  intro n
  have h := lintegral_mono' (particles_domination μ ν _ ENNReal.ofReal_ne_top hd n)
    (le_refl (fun x : Fin n → E => weight u K x))
  rw [lintegral_smul_measure,smul_eq_mul] at h
  refine le_trans (mul_le_mul_left' h _) ?_
  have h1 : ENNReal.ofReal (z/C) * ENNReal.ofReal C = ENNReal.ofReal z := by
    rw [← ENNReal.ofReal_mul (div_pos hz hc).le,div_mul_cancel₀ _ hc.ne']
  have hcoeff : coeff (ENNReal.ofReal (z/C)) n * ENNReal.ofReal C ^ n =
      coeff (ENNReal.ofReal z) n := by
    unfold coeff
    rw [div_eq_mul_inv,mul_right_comm,← mul_pow,h1,div_eq_mul_inv]
  apply le_of_eq
  rw [← mul_assoc,hcoeff]
  rfl

theorem trial_energy_nonneg {V : E × E → ℝ} {H : E → ℝ} (hz : 0 < z)
    (hs : ∀ a b, V (a,b) = V (b,a)) (hv : Integrable V (ν.prod ν)) (hh : Integrable H ν)
    (hu : ∀ᵐ x ∂ν, u x = ENNReal.ofReal (exp (-H x)))
    (hp : ∀ᵐ y ∂ν.prod ν, K y.1 y.2 = ENNReal.ofReal (exp (-V y)))
    (hZ : partition ν (ENNReal.ofReal z) u K ≠ ∞) : 0 ≤ ∫ y, V y ∂ν.prod ν := by
  let I := fun n => ∫⁻ x, weight u K x ∂tuples ν n
  let c := coeff (ENNReal.ofReal z)
  have hfin : (∑' n, c n * I n) ≠ ∞ := hZ
  have hI (n : ℕ) : I n ≠ ∞ := by
    have hn := (ENNReal.le_tsum (f:=fun n => c n * I n) n).trans_lt hfin.lt_top
    have h0 : c n ≠ 0 := (ENNReal.div_pos (pow_ne_zero n (ENNReal.ofReal_pos.mpr hz).ne')
      (ENNReal.natCast_ne_top n.factorial)).ne'
    intro hi
    rw [hi,ENNReal.mul_top h0] at hn
    exact lt_irrefl _ hn
  let F (n : ℕ) (x : Fin n → E) := exp (-energy V H x)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (particles ν n) :=
    Real.continuous_exp.comp_aestronglyMeasurable (energy_mean ν V H hv hh n).1.neg.aestronglyMeasurable
  have he (n : ℕ) : I n = ∫⁻ x, ENNReal.ofReal (F n x) ∂particles ν n :=
    lintegral_congr_ae (weight_exp_ae hs hu hp n)
  have hi (n : ℕ) : Integrable (F n) (particles ν n) := by
    have h := hI n
    rw [he n] at h
    have ht := integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable.ennreal_ofReal h
    simpa only [F,ENNReal.toReal_ofReal (exp_pos _).le] using ht
  have hsum : Summable (partitionTerm ν V H z) := by
    refine (ENNReal.summable_toReal hfin).congr fun n => ?_
    have he' : (∫ x, F n x ∂particles ν n) = (I n).toReal := by
      rw [he n]
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le) (hm n)
    change (c n * I n).toReal = z^n / (n.factorial : ℝ) * ∫ x, F n x ∂particles ν n
    rw [he',ENNReal.toReal_mul]
    simp only [c,coeff,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal hz.le,
      ENNReal.toReal_natCast]
  exact partition_energy_nonneg ν (fun _ => 1) (C:=1) zero_lt_one hz
    (ae_of_all _ fun _ => le_rfl) ν (by simp) V H hv hh hi hsum

#print axioms trial_partition_le
#print axioms trial_energy_nonneg
end Paper2.WindowGNZ
end
