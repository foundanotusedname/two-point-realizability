import Pilot.Paper2Full.BoltzmannCampbell
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Recover pointwise insertion expectations by testing against the
measurable subsets of a window, without choosing an exceptional point. -/
open MeasureTheory Set Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {p q : Space d → Space d → ℝ≥0∞} {P : Measure Ω} [SFinite P]
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {z : ℝ≥0∞}

theorem density_on (hs : MeasurableSet s) {F : Space d → ℝ≥0∞} {c : ℝ≥0∞}
    (hm : Measurable F) (he : ∀ b, MeasurableSet b → b ⊆ s →
      (∫⁻ a in b, F a) = volume b * c) :
    ∀ᵐ a ∂volume.restrict s, F a = c := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm (show Measurable (fun _ : Space d => c) from measurable_const)
  intro b hb _
  rw [Measure.restrict_restrict hb,he _ (hb.inter hs) inter_subset_right,setLIntegral_const,mul_comm]

theorem field_average_meas (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (c : ℝ≥0∞) : Measurable (fun a => ∫⁻ ω, c * field p q (Z ω) a ∂P) := by
  obtain ⟨V,hV,eV⟩ := field_version hp hq
  have hm : Measurable (fun t : Space d × Ω => c * V (Z t.2,t.1)) :=
    measurable_const.mul (hV.comp ((hz.comp measurable_snd).prodMk measurable_fst))
  have he : (fun a => ∫⁻ ω, c * field p q (Z ω) a ∂P) =
      fun a => ∫⁻ ω, c * V (Z ω,a) ∂P := by
    funext a
    apply lintegral_congr_ae
    filter_upwards [hl] with ω hω
    rw [eV _ hω]
  rw [he]
  exact hm.lintegral_prod_right' (ν:=P)

theorem mean_rate (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hs : MeasurableSet s) {ρ : ℝ} (hρ : ∀ b, MeasurableSet b →
      (∫⁻ ω, Z ω b ∂P) = volume b * ENNReal.ofReal ρ)
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a)
    (hd : Resamples P Z s (volume.restrict s) z (field p q) (interaction p q)) :
    ∀ᵐ a ∂volume.restrict s, (∫⁻ ω, z * field p q (Z ω) a ∂P) = ENNReal.ofReal ρ := by
  apply density_on hs (field_average_meas hz hl hp hq z)
  intro b hb hbs
  exact (rate_test hz hl hs hp hq hsp hsq hd hb hbs).symm.trans (hρ b hb)

#print axioms density_on
#print axioms field_average_meas
#print axioms mean_rate
end Paper2.WindowGNZ
end
