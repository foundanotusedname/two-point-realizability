import Pilot.Paper2Full.RepulsiveRealization

/-! Removing a unit truncation on a counting measure. A finite integral
of the clipped function forces all its large values into a finite set. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1100000
variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sum_finite_on_finite {ξ : Measure E} (hξ : ∀ a, ξ {a} ≤ 1) {p : E → ℝ≥0∞}
    {A : Set E} (hA : A.Finite) (hp : ∀ a ∈ A, p a ≠ ∞) :
    (∫⁻ x in A, p x ∂ξ) ≠ ∞ := by
  classical
  rw [← hA.coe_toFinset,lintegral_finset]
  exact ENNReal.sum_ne_top.mpr fun x hx => ENNReal.mul_ne_top (hp x (hA.mem_toFinset.mp hx))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hξ x))

theorem remove_clip {ξ : Measure E} {S : Set E} (_hS : S.Countable)
    (he : ξ = Measure.count.restrict S) {p : E → ℝ≥0∞} (hp : Measurable p)
    (hfin : ∀ᵐ x ∂ξ, p x ≠ ∞) (hi : (∫⁻ x, min (p x) 1 ∂ξ) ≠ ∞) :
    (∫⁻ x, p x ∂ξ) ≠ ∞ := by
  let A := {x | 1 ≤ p x}
  have ha : MeasurableSet A := measurableSet_le measurable_const hp
  have hb : ξ A ≠ ∞ := by
    refine ne_top_of_le_ne_top hi ?_
    have hle : (∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ξ) ≤ ∫⁻ x, min (p x) 1 ∂ξ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact le_min hx le_rfl
      · simp [hx]
    rwa [lintegral_indicator ha,setLIntegral_one] at hle
  have hsmall : (∫⁻ x in Aᶜ, p x ∂ξ) ≠ ∞ := by
    have hh : (∫⁻ x in Aᶜ, p x ∂ξ) = ∫⁻ x in Aᶜ, min (p x) 1 ∂ξ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem ha.compl] with x hx
      exact (min_eq_left (le_of_not_ge (show ¬ 1 ≤ p x from hx))).symm
    rw [hh]
    exact ne_top_of_le_ne_top hi (lintegral_mono' Measure.restrict_le_self (le_refl (fun x => min (p x) 1)))
  have hlarge : (∫⁻ x in A, p x ∂ξ) ≠ ∞ := by
    rw [he,Measure.restrict_restrict ha]
    rw [he,Measure.restrict_apply ha] at hb
    have hA : (A ∩ S).Finite := by
      by_contra h'
      exact hb (Measure.count_apply_infinite h')
    apply sum_finite_on_finite (fun _ => (Measure.count_singleton _).le) hA
    intro x hx htop
    have hz : ξ {x} = 0 := by
      apply measure_mono_null _ (ae_iff.mp hfin)
      exact singleton_subset_iff.mpr (not_not.mpr htop)
    rw [he,Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr hx.2),Measure.count_singleton] at hz
    exact one_ne_zero hz
  rw [← lintegral_add_compl p ha]
  exact ENNReal.add_ne_top.mpr ⟨hlarge,hsmall⟩

#print axioms sum_finite_on_finite
#print axioms remove_clip
end Paper2.Canonical
end
