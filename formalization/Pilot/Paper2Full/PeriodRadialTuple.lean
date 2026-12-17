import Pilot.Paper2Full.PeriodTupleLaw
import Pilot.Paper2Full.BoltzmannCampbell

/-! Lift one DLR window to its tuple law, retaining the exterior mixture identity. -/
open Set Metric Filter Topology MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ
  Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem radial_tuple_law (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Measure (Space d))
    (hm : Measurable Z) (hl : ∀ᵐ sample ∂P, IsLocallyFiniteMeasure (Z sample))
    {s : Set (Space d)} (hs : MeasurableSet s) {v : Space d → ℝ} (hv : Continuous v)
    {z : ℝ≥0∞} (hd : Resamples P Z s (volume.restrict s) z
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0))
      (interaction (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0))) :
    ∃ B : Measure (Box (Space d)), IsProbabilityMeasure B ∧
      (∀ H : Box (Space d) → ℝ≥0∞, Measurable H →
        (∫⁻ x, H x ∂B) = ∫⁻ sample, ∫⁻ x, H x ∂law (volume.restrict s) z
          (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0) ((Z sample).restrict sᶜ))
          (interaction (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) ∂P) ∧
      B.map (fun x => fill 0 x.2) = (P.map Z).map (fun ξ => ξ.restrict s) := by
  let p (x y : Space d) := ENNReal.ofReal (v (x-y))
  let q (_ _ : Space d) : ℝ≥0∞ := 0
  have hp : Measurable (Function.uncurry p) := (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hq : Measurable (Function.uncurry q) := measurable_const
  have hk : Measurable (Function.uncurry (interaction p q)) := factor_meas.comp (hp.prodMk hq)
  obtain ⟨W,hW,hw⟩ := field_version hp hq
  refine tuple_marginal_with_law P Z hm volume hs (V := fun ξ a => W (ξ,a)) hW hk ?_ hd
  filter_upwards [hl] with sample hsample
  haveI : IsLocallyFiniteMeasure (Z sample) := hsample
  have hloc : IsLocallyFiniteMeasure ((Z sample).restrict sᶜ) :=
    Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  exact funext (hw _ hloc)

#print axioms radial_tuple_law
end Paper2.Period
