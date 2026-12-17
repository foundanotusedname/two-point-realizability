import Pilot.Paper2Full.RadialProposalLimit
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Configuration measures for both sides of the insertion identity.
The right side is defined by a pushforward after weighting the product
law of the insertion location and the old configuration. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2700000
variable {d : ℕ}

def postInsertion (p : Space d × Measure (Space d)) := p.2 + Measure.dirac p.1

theorem postInsertion_meas (d : ℕ) : Measurable (postInsertion (d:=d)) :=
  measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)

def insertionLaw (P : Measure (Measure (Space d))) (s : Set (Space d))
    (z : ℝ≥0∞) (V : Measure (Space d) × Space d → ℝ≥0∞) :=
  (((volume.restrict s).prod P).withDensity (fun p => z * V (p.2,p.1))).map postInsertion

theorem insertionLaw_test (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) (s : Set (Space d)) (z : ℝ≥0∞)
    (v : Space d → ℝ) {V : Measure (Space d) × Space d → ℝ≥0∞} (hm : Measurable V)
    (he : ∀ ξ, IsLocallyFiniteMeasure ξ → ∀ a, V (ξ,a) = rateField v ξ a)
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ ξ, H ξ ∂insertionLaw P s z V) = ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂P := by
  have hd : Measurable (fun p : Space d × Measure (Space d) => z * V (p.2,p.1)) :=
    measurable_const.mul (hm.comp (measurable_snd.prodMk measurable_fst))
  have hf : Measurable (fun p : Space d × Measure (Space d) => z * V (p.2,p.1) * H (postInsertion p)) :=
    hd.mul (hh.comp (postInsertion_meas d))
  rw [insertionLaw,lintegral_map hh (postInsertion_meas d),lintegral_withDensity_eq_lintegral_mul _ hd (show Measurable (fun p => H (postInsertion p)) from hh.comp (postInsertion_meas d))]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro a
  apply lintegral_congr_ae
  filter_upwards [hl] with ξ hξ
  change z * V (ξ,a) * H (ξ + Measure.dirac a) = z * rateField v ξ a * H (ξ + Measure.dirac a)
  rw [he ξ hξ a]

theorem insertionLaw_finite (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) {s : Set (Space d)} (hs : volume s ≠ ∞)
    {z : ℝ≥0∞} (hz : z ≠ ∞) (v : Space d → ℝ)
    {V : Measure (Space d) × Space d → ℝ≥0∞} (hm : Measurable V)
    (he : ∀ ξ, IsLocallyFiniteMeasure ξ → ∀ a, V (ξ,a) = rateField v ξ a) :
    IsFiniteMeasure (insertionLaw P s z V) := by
  constructor
  rw [← one_mul ((insertionLaw P s z V) univ),← lintegral_const,
    insertionLaw_test P hl s z v hm he measurable_const]
  refine lt_of_le_of_lt (lintegral_mono (g:=fun _ => z * 1) ?_) ?_
  · intro a
    refine (lintegral_mono (proposal_bound z v (H:=fun _ => 1) (fun _ => le_rfl) a)).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  · rw [setLIntegral_const,mul_one]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hz hs)

theorem insertionLaw_local (P : Measure (Measure (Space d))) [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) (s : Set (Space d)) (z : ℝ≥0∞)
    (V : Measure (Space d) × Space d → ℝ≥0∞) :
    ∀ᵐ ξ ∂insertionLaw P s z V, IsLocallyFiniteMeasure ξ := by
  rw [insertionLaw,ae_map_iff (postInsertion_meas d).aemeasurable (window_local_locus d)]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h : ∀ᵐ p ∂(volume.restrict s).prod P, IsLocallyFiniteMeasure p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=volume.restrict s) (ν:=P)).ae hl
  filter_upwards [h] with p hp
  exact (withAtom p.1 ⟨p.2,hp⟩).property

#print axioms postInsertion_meas
#print axioms insertionLaw_test
#print axioms insertionLaw_finite
#print axioms insertionLaw_local
end Paper2.Selection
end
