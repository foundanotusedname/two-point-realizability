import Pilot.Paper2Full.RadialResampling
import Pilot.Paper2Full.RadialLocalField
import Pilot.Paper2Full.RadialGNZLaw

/-! The local resampling identity for the actual repulsive energy. We
work with the original field on all configurations of full probability,
including the exterior restrictions, not a new choice of interaction. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3200000
variable {d : ℕ}

theorem radial_resamples (P : Measure (Measure (Space d))) [IsFiniteMeasure P]
    {s : Set (Space d)} (hs : MeasurableSet s) (μ : Measure (Space d)) [SigmaFinite μ]
    [IsFiniteMeasure (μ.restrict s)] {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) {z : ℝ≥0∞} (hz : z ≠ ∞)
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) (hp : ∀ᵐ ξ ∂P, ∃ n : ℕ, ξ s = (n:ℝ≥0∞))
    (h : ∀ G : Measure (Space d) → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ,
        z * field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0) ξ a *
          G (ξ + Measure.dirac a) ∂P ∂μ) :
    Resamples P id s (μ.restrict s) z
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) (repulsion v) := by
  let p := fun x y : Space d => ENNReal.ofReal (v (x-y))
  let q := fun _ _ : Space d => (0:ℝ≥0∞)
  have hpm : Measurable (Function.uncurry p) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hqm : Measurable (Function.uncurry q) := measurable_const
  have bu (η : Measure (Space d)) (a : Space d) : field p q η a ≤ 1 := by
    simp only [field,q,lintegral_zero]
    exact repulsive_factor_le _
  obtain ⟨W,hw,ew,bw,sw⟩ := measurable_field_extension (field_version hpm hqm)
    (field_split hpm hqm) bu
  obtain ⟨hk,hsym,bk⟩ := repulsion_data hv hr
  have hwins (G : Measure (Space d) → ℝ≥0∞) (hg : Measurable G) :
      (∫⁻ ξ, ξ s * G ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, z * W ξ a * G (ξ + Measure.dirac a) ∂P ∂μ := by
    rw [h G hg]
    apply lintegral_congr
    intro a
    apply lintegral_congr_ae
    filter_upwards [hl] with ξ hξ
    rw [ew ξ hξ]
  have hrw := resamples_of_insertion P hs μ hw hk hsym sw bw bk hz hp hwins
  have he : ∀ᵐ ξ ∂P, W (ξ.restrict sᶜ) = field p q (ξ.restrict sᶜ) := by
    filter_upwards [hl] with ξ hξ
    exact ew _ (Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self)
  refine ⟨?_,?_⟩
  · filter_upwards [he,hrw.1] with ξ hξ hfin
    change partition (μ.restrict s) z (W (ξ.restrict sᶜ)) (repulsion v) ≠ ∞ at hfin
    rw [hξ] at hfin
    exact hfin
  · intro H hh
    refine (hrw.2 H hh).trans (lintegral_congr_ae ?_)
    filter_upwards [he] with ξ hξ
    simp only [id_eq,hξ,p,q]

#print axioms radial_resamples
end Paper2.Selection
end
