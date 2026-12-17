import Pilot.Paper3Full.PoissonBudget
import Pilot.Paper3Full.PoissonPairDensity

/-! Earliest admissible pass times at fixed intensity. This proof compares
nonnegative integrals directly, without a change of scale. -/
open MeasureTheory Real Set Paper3.PoissonBudget Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonEarliest
variable {p q : ℝ → ℝ} {B C H T : ℝ}

abbrev times : Measure ℝ := volume.restrict (Ici (0:ℝ))

def density (p : ℝ → ℝ) (B t : ℝ) := p t * exp (-(t * B))

theorem density_meas (hp : Measurable p) (B : ℝ) : Measurable (density p B) :=
  hp.mul (measurable_id.mul_const B).neg.exp

theorem density_nonneg (bp : ∀ t, p t ∈ Icc (0:ℝ) 1) (B t : ℝ) : 0 ≤ density p B t :=
  mul_nonneg (bp t).1 (exp_pos _).le

theorem density_mass (bp : ∀ t, p t ∈ Icc (0:ℝ) 1) (B : ℝ) :
    (∫⁻ t, ENNReal.ofReal (density p B t) ∂times) = mass p B := by
  apply lintegral_congr
  intro t
  exact ENNReal.ofReal_mul (bp t).1

theorem cutoff_eq_one (B T : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (T/B)) :
    cutoff B B T t = 1 := by
  rw [cutoff,indicator_of_mem ht,allTime,indicator_of_mem (mem_Ici.mpr ht.1)]
  simp

theorem constant_integral (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (B : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ t, ENNReal.ofReal (a * density p B t) ∂times) = ENNReal.ofReal a * mass p B := by
  simp_rw [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul _ (density_meas hp B).ennreal_ofReal,density_mass bp]

/-- The comparison still holds if the weighted integral of the competing
pass rule is infinite. Only the common unweighted mass is cancelled. -/
theorem weighted_cutoff (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (he : mass (cutoff B B T) B = mass p B) (hf : mass p B ≠ ∞)
    {w : ℝ → ℝ} (hw : Monotone w) (hw0 : ∀ t, 0 ≤ w t) :
    (∫⁻ t, ENNReal.ofReal (density (cutoff B B T) B t * w t) ∂times) ≤
    ∫⁻ t, ENNReal.ofReal (density p B t * w t) ∂times := by
  let a := w (T/B)
  have ha : 0 ≤ a := hw0 _
  have hq := cutoff_meas B B T
  have bq := cutoff_mem (le_refl B) T
  have hk : ENNReal.ofReal a * mass p B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have he' : ENNReal.ofReal a * mass p B =
      ∫⁻ t, ENNReal.ofReal (a * density (cutoff B B T) B t) ∂times := by
    rw [constant_integral hq bq B ha,he]
  apply ENNReal.le_of_add_le_add_right hk
  conv_lhs => rw [← constant_integral hp bp B ha]
  conv_rhs => rw [he']
  rw [← lintegral_add_right _ (measurable_const.mul (density_meas hp B)).ennreal_ofReal,
    ← lintegral_add_right _ (measurable_const.mul (density_meas hq B)).ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have h1 := density_nonneg bp B t
  have h2 := density_nonneg bq B t
  rw [← ENNReal.ofReal_add (mul_nonneg h2 (hw0 t)) (mul_nonneg ha h1),
    ← ENNReal.ofReal_add (mul_nonneg h1 (hw0 t)) (mul_nonneg ha h2)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt t (T/B) with h | h
  · have hd : density p B t ≤ density (cutoff B B T) B t := by
      unfold density
      rw [cutoff_eq_one B T ⟨ht,h⟩]
      exact mul_le_mul_of_nonneg_right (bp t).2 (exp_pos _).le
    have hw' : w t ≤ a := hw h
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hw')]
  · have hd : density (cutoff B B T) B t ≤ density p B t := by
      have hn : t ∉ Icc (0:ℝ) (T/B) := fun g => (not_le.mpr h) g.2
      rw [density,cutoff,indicator_of_not_mem hn,zero_mul]
      exact h1
    have hw' : a ≤ w t := hw h.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hw')]

def cross (p q : ℝ → ℝ) (B C s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (density p B s * (density q B t * exp (min s t * C)))

def pair (p q : ℝ → ℝ) (B C : ℝ) := ∫⁻ s, ∫⁻ t, cross p q B C s t ∂times ∂times

theorem cross_meas (hp : Measurable p) (hq : Measurable q) (B C : ℝ) :
    Measurable (Function.uncurry (cross p q B C)) :=
  (((density_meas hp B).comp measurable_fst).mul (((density_meas hq B).comp measurable_snd).mul
    (((measurable_fst.min measurable_snd).mul_const C).exp))).ennreal_ofReal

theorem pair_swap (hp : Measurable p) (hq : Measurable q) (B C : ℝ) :
    pair p q B C = pair q p B C := by
  unfold pair
  rw [lintegral_lintegral_swap (f:=cross p q B C) (cross_meas hp hq B C).aemeasurable]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro s
  unfold cross
  rw [min_comm s t,mul_left_comm]

theorem pair_self (p : ℝ → ℝ) (B C : ℝ) : pair p p B C = pairTime p B C := by
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro t
  unfold cross density pairKernel
  rw [show -((s+t)*B) = -(s*B)+ -(t*B) by ring,exp_add,exp_add]
  congr 1
  ring

theorem pair_cutoff (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (bq : ∀ t, q t ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (he : mass (cutoff B B T) B = mass p B) (hf : mass p B ≠ ∞) :
    pair q (cutoff B B T) B C ≤ pair q p B C := by
  apply lintegral_mono
  intro s
  have hn := density_nonneg bq B s
  have hw : Monotone (fun t => exp (min s t * C)) := by
    intro x y hxy
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_min_left s hxy) hC)
  have heq (r : ℝ → ℝ) (hr : Measurable r) :
      (∫⁻ t, cross q r B C s t ∂times) = ENNReal.ofReal (density q B s) *
      (∫⁻ t, ENNReal.ofReal (density r B t * exp (min s t * C)) ∂times) := by
    unfold cross
    simp_rw [ENNReal.ofReal_mul hn]
    exact lintegral_const_mul _ ((density_meas hr B).mul
      ((measurable_const.min measurable_id).mul_const C).exp).ennreal_ofReal
  dsimp only
  rw [heq _ (cutoff_meas B B T),heq _ hp]
  exact mul_le_mul_left' (weighted_cutoff hp bp he hf hw (fun _ => (exp_pos _).le)) _

theorem cutoff_le (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hC : 0 ≤ C) (he : mass (cutoff B B T) B = mass p B) (hf : mass p B ≠ ∞) :
    pairTime (cutoff B B T) B C ≤ pairTime p B C := by
  rw [← pair_self,← pair_self]
  exact (pair_cutoff hp bp (cutoff_mem (le_refl B) T) hC he hf).trans
    ((pair_swap (cutoff_meas B B T) hp B C).le.trans (pair_cutoff hp bp bp hC he hf))

theorem earliest (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (hB : 0 < B) (hC : 0 ≤ C) (hH : 0 < H) (hH1 : H < 1)
    (hm : mass p B = ENNReal.ofReal (H/B)) :
    pairTime (cutoff B B (-log (1-H))) B C ≤ pairTime p B C := by
  have ht : 0 < -log (1-H) := neg_pos.mpr (log_neg (by linarith) (by linarith))
  apply cutoff_le hp bp hC
  · rw [cutoff_mass hB ht.le,neg_neg,exp_log (by linarith : 0 < 1-H),sub_sub_cancel,hm]
  · rw [hm]
    exact ENNReal.ofReal_ne_top

theorem density_max (bp : ∀ t, p t ∈ Icc (0:ℝ) 1) (B : ℝ) :
    ∀ᵐ t ∂times, ENNReal.ofReal (density p B t) ≤ ENNReal.ofReal (density (allTime B B) B t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have he : allTime B B t = 1 := by rw [allTime,indicator_of_mem ht]; simp
  apply ENNReal.ofReal_le_ofReal
  unfold density
  rw [he]
  exact mul_le_mul_of_nonneg_right (bp t).2 (exp_pos _).le

theorem mass_le (bp : ∀ t, p t ∈ Icc (0:ℝ) 1) (hB : 0 < B) :
    mass p B ≤ ENNReal.ofReal (1/B) := by
  rw [← allTime_mass hB B,← density_mass bp,← density_mass (allTime_mem (le_refl B))]
  exact lintegral_mono_ae (density_max bp B)

theorem full_density (bp : ∀ t, p t ∈ Icc (0:ℝ) 1) (hB : 0 < B)
    (hm : mass p B = ENNReal.ofReal (1/B)) :
    ∀ᵐ t ∂times, density p B t = density (allTime B B) B t := by
  have bq := allTime_mem (le_refl B)
  have h1 := density_mass bp B
  have h2 := density_mass bq B
  have he := ae_eq_of_ae_le_of_lintegral_le (density_max bp B)
    (by rw [h1,hm]; exact ENNReal.ofReal_ne_top)
    (density_meas (allTime_meas B B) B).ennreal_ofReal.aemeasurable
    (by rw [h1,h2,hm,allTime_mass hB])
  filter_upwards [he] with t ht
  exact (ENNReal.ofReal_eq_ofReal_iff (density_nonneg bp B t) (density_nonneg bq B t)).mp ht

theorem earliest_full (bp : ∀ t, p t ∈ Icc (0:ℝ) 1) (hB : 0 < B)
    (hm : mass p B = ENNReal.ofReal (1/B)) (C : ℝ) :
    pairTime (allTime B B) B C = pairTime p B C := by
  have he := full_density bp hB hm
  rw [← pair_self,← pair_self]
  apply lintegral_congr_ae
  filter_upwards [he] with s hs
  apply lintegral_congr_ae
  filter_upwards [he] with t ht
  simp only [cross,hs,ht]

theorem pair_zero (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1) (B : ℝ) :
    pairTime p B 0 = (mass p B)^2 := by
  rw [← pair_self]
  unfold pair cross
  simp only [mul_zero,exp_zero,mul_one,ENNReal.ofReal_mul (density_nonneg bp B _)]
  have hm := (density_meas hp B).ennreal_ofReal
  simp_rw [lintegral_const_mul _ hm]
  rw [lintegral_mul_const _ hm,density_mass bp,pow_two]

theorem pair_lower (hp : Measurable p) (bp : ∀ t, p t ∈ Icc (0:ℝ) 1)
    (B : ℝ) (hC : 0 ≤ C) : (mass p B)^2 ≤ pairTime p B C := by
  rw [← pair_zero hp bp B]
  unfold pairTime
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  unfold pairKernel
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (bp s).1 (bp t).1)
  exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hC (le_min hs ht)) _)

#print axioms density_meas
#print axioms density_nonneg
#print axioms density_mass
#print axioms cutoff_eq_one
#print axioms constant_integral
#print axioms weighted_cutoff
#print axioms cross_meas
#print axioms pair_swap
#print axioms pair_self
#print axioms pair_cutoff
#print axioms cutoff_le
#print axioms earliest
#print axioms density_max
#print axioms mass_le
#print axioms full_density
#print axioms earliest_full
#print axioms pair_zero
#print axioms pair_lower
end Paper3.PoissonEarliest
end
