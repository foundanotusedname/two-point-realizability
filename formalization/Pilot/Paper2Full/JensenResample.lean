import Pilot.Paper2Full.JensenEnergy
import Pilot.Paper2Full.WindowResample
import Pilot.Paper2Full.CrossMoment

/-! The first moment law makes the two exterior terms finite almost surely.
Only the normalization clause of the actual Gibbs update is needed here. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1200000
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {Z : Ω → Measure (Space d)} {ρ : ℝ} {p q : Space d → ℝ≥0∞}
  {s : Set (Space d)}

omit [IsProbabilityMeasure P] in
theorem exterior_finite_ae (hm : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hfirst : ∀ A, MeasurableSet A → (∫⁻ ω, Z ω A ∂P) = volume A * ENNReal.ofReal ρ)
    (hb : volume s < ∞) (hp : Measurable p) (hi : (∫⁻ x, p x) ≠ ∞) :
    ∀ᵐ ω ∂P, (∫⁻ x in s, ∫⁻ y, p (x-y) ∂(Z ω).restrict sᶜ) ≠ ∞ := by
  let r := fun y => ∫⁻ x in s, p (x-y)
  have hw : Measurable (Function.uncurry (fun x y => p (x-y))) :=
    hp.comp (measurable_fst.sub measurable_snd)
  have hr : Measurable r := hw.lintegral_prod_left
  have hi' : (∫⁻ y, r y) ≠ ∞ := by
    unfold r
    rw [← lintegral_lintegral_swap (μ:=volume.restrict s) (ν:=volume) hw.aemeasurable]
    simp_rw [lintegral_sub_left_eq_self p]
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hi hb.ne
  obtain ⟨U,hU,eU⟩ := measurable_version hm (f:=fun _ y => r y) (hr.comp measurable_snd)
  have hfin : (∫⁻ ω, U ω ∂P) ≠ ∞ := by
    have he : U =ᵐ[P] fun ω => ∫⁻ y, r y ∂Z ω := hl.mono fun ω hω => eU ω hω
    rw [lintegral_congr_ae he,first_test hm hfirst hr]
    exact ENNReal.mul_ne_top hi' ENNReal.ofReal_ne_top
  filter_upwards [hl,ae_lt_top hU hfin] with ω hω h
  rw [eU ω hω] at h
  apply ne_top_of_le_ne_top h.ne
  refine le_trans (lintegral_mono (fun x => lintegral_mono' Measure.restrict_le_self
    (le_refl (fun y => p (x-y))))) ?_
  exact (lintegral_lintegral_swap (μ:=volume.restrict s) (ν:=Z ω) hw.aemeasurable).le

theorem resample_energy_nonneg {k : Space d → ℝ} (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ x, 0 ≤ k x) (hk : (∫ x, k x) = 1)
    (hb : MeasurableSet s) (hb' : volume s < ∞) (hsup : Function.support k ⊆ s)
    (hp : Measurable p) (hq : Measurable q) (hep : ∀ x, p (-x) = p x) (heq : ∀ x, q (-x) = q x)
    (hip : (∫⁻ x, p x) ≠ ∞) (hiq : (∫⁻ x, q x) ≠ ∞)
    (hm : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hfirst : ∀ A, MeasurableSet A → (∫⁻ ω, Z ω A ∂P) = volume A * ENNReal.ofReal ρ)
    {z : ℝ≥0∞} (hz : z ≠ 0) (hzt : z ≠ ∞)
    (hd : Resamples P Z s (volume.restrict s) z
      (field (fun a b => p (a-b)) (fun a b => q (a-b)))
      (interaction (fun a b => p (a-b)) (fun a b => q (a-b)))) :
    0 ≤ ∫ u, ((p u).toReal - (q u).toReal) * targetKernel k u := by
  have ha := exterior_finite_ae hm hl hfirst hb' hp hip
  have hq' := exterior_finite_ae hm hl hfirst hb' hq hiq
  obtain ⟨ω,hω,h1,h2,h3⟩ := (hl.and (ha.and (hq'.and hd.1))).exists
  haveI : IsLocallyFiniteMeasure (Z ω) := hω
  exact jensen_energy_nonneg hs hc hn hk hb hb' hsup hp hq hep heq hip hiq
    ((Z ω).restrict sᶜ) h1 h2 hz hzt h3

#print axioms exterior_finite_ae
#print axioms resample_energy_nonneg
end Paper2.WindowGNZ
end
