import Pilot.Paper2Full.PeriodScaleWindow

/-!
# Covariance of the grand canonical resampling equation

Full configurations, including the exterior atoms, are dilated. For a
window in the new coordinates only its inverse image is used in the
original specification. All test functions of the resulting unordered
configuration are allowed.
-/

open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {a : ℝ} {s : Set (Space d)} {P : Measure Ω} {Z : Ω → Measure (Space d)}
  {z : ℝ≥0∞} {p q : Space d → Space d → ℝ≥0∞}

theorem transported_resampling (ha : 0 < a) (hs : MeasurableSet s)
    (h : Resamples P Z ((fun y => a • y) ⁻¹' s)
      (volume.restrict ((fun y => a • y) ⁻¹' s)) z (field p q) (interaction p q)) :
    let p' := fun u v => p (a⁻¹ • u) (a⁻¹ • v)
    let q' := fun u v => q (a⁻¹ • u) (a⁻¹ • v)
    Resamples P (fun uSample => (Z uSample).map (fun y => a • y)) s (volume.restrict s)
      (z * ENNReal.ofReal ((a ^ d)⁻¹)) (field p' q') (interaction p' q') := by
  have hm : Measurable (fun y : Space d => a • y) := measurable_const.smul measurable_id
  constructor
  · filter_upwards [h.1] with uSample huSample
    rw [Measure.restrict_map hm hs.compl,scaled_partition ha hs]
    exact huSample
  · intro H hH
    have ht := h.2 (fun η => H (η.map (fun y => a • y)))
      (hH.comp (Measure.measurable_map _ hm))
    refine ht.trans (lintegral_congr ?_)
    intro uSample
    rw [Measure.restrict_map hm hs.compl,scaled_update_average ha hs,preimage_compl]

theorem transported_activity {z : ℝ≥0∞} (ha : 0 < a) (hz : 0 < z) (hf : z ≠ ∞) (d : ℕ) :
    0 < z * ENNReal.ofReal ((a ^ d)⁻¹) ∧ z * ENNReal.ofReal ((a ^ d)⁻¹) ≠ ∞ :=
  ⟨ENNReal.mul_pos hz.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne',ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top⟩

theorem transported_all_windows (ha : 0 < a)
    (h : ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
      Resamples P Z t (volume.restrict t) z (field p q) (interaction p q)) :
    let p' := fun u v => p (a⁻¹ • u) (a⁻¹ • v)
    let q' := fun u v => q (a⁻¹ • u) (a⁻¹ • v)
    ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
      Resamples P (fun uSample => (Z uSample).map (fun y => a • y)) t (volume.restrict t)
        (z * ENNReal.ofReal ((a ^ d)⁻¹)) (field p' q') (interaction p' q') := by
  intro p' q' t ht hb
  have hm : Measurable (fun y : Space d => a • y) := measurable_const.smul measurable_id
  apply transported_resampling ha ht
  apply h _ (hm ht)
  have hc : Continuous (fun y : Space d => a⁻¹ • y) := continuous_const.smul continuous_id
  apply (hb.isCompact_closure.image hc).isBounded.subset
  intro x hx
  exact ⟨a • x,subset_closure hx,inv_smul_smul₀ ha.ne' x⟩

#print axioms transported_resampling
#print axioms transported_activity
#print axioms transported_all_windows

end Paper2.Period
