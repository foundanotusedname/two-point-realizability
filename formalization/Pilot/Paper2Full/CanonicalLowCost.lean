import Pilot.Paper2Full.CanonicalAtomic

/-! A unit atom pays its entire clipped cost. Below threshold no atom can
have been clipped. This gives a useful estimate even for a submeasure of
the counting measure, such as the configuration following deletion. -/
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1200000
variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]

theorem atom_cost_le {μ : Measure E} {x : E} (hx : μ {x} = 1) (f : E → ℝ≥0∞) :
    f x ≤ ∫⁻ y, f y ∂μ := by
  have he : (∫⁻ y, ({x} : Set E).indicator (fun _ => f x) y ∂μ) = f x := by
    rw [lintegral_indicator (measurableSet_singleton _),setLIntegral_const,hx,mul_one]
  refine he.ge.trans (lintegral_mono ?_)
  intro y
  by_cases hy : y = x
  · subst y
    simp
  · simp [hy]

theorem low_cost_of_clip {μ ν : Measure E} {S : Set E} (hs : S.Countable)
    (he : μ = Measure.count.restrict S) (hle : ν ≤ μ) {p : E → ℝ≥0∞}
    (hp : Measurable p) {M : ℝ≥0∞} (hm : M ≠ 0) (ht : M ≠ ∞)
    (hl : (∫⁻ x, min (p x / M) 1 ∂μ) < 1) : (∫⁻ x, p x ∂ν) ≤ M := by
  have ha : ∀ᵐ x ∂μ, μ {x} = 1 := by
    rw [he]
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hx), Measure.count_singleton]
  have hpc : (fun x => p x) =ᵐ[μ] fun x => M * min (p x / M) 1 := by
    filter_upwards [ha] with x hx
    have hlt : min (p x / M) 1 < 1 :=
      (atom_cost_le hx (fun y => min (p y / M) 1)).trans_lt hl
    have hle' : p x / M ≤ 1 := by
      by_contra! hgt
      rw [min_eq_right hgt.le] at hlt
      exact lt_irrefl _ hlt
    rw [min_eq_left hle',mul_comm,ENNReal.div_mul_cancel hm ht]
  refine (lintegral_mono' hle (le_refl p)).trans ?_
  rw [lintegral_congr_ae hpc,lintegral_const_mul _ ((hp.div_const M).min measurable_const)]
  exact (mul_le_mul_left' hl.le M).trans_eq (mul_one M)

#print axioms atom_cost_le
#print axioms low_cost_of_clip
end Paper2.Canonical
end
