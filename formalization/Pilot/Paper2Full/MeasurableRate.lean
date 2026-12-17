import Pilot.Paper2Full.RealPotential
import Pilot.Paper2Full.TiltReal

/-! A single jointly measurable insertion rate for all spatial tests. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare Real
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1100000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {z : ℝ} {p q : Space d → ℝ≥0∞} {ρ : ℝ} {g : Space d → ℝ}

omit [IsProbabilityMeasure P] in
theorem measurable_rate (h : IsPair P Z ρ g) (hp : Measurable p) (hq : Measurable q) (z : ℝ) :
    ∃ L : Space d → Ω → ℝ, Measurable (Function.uncurry L) ∧
      ∀ a, L a =ᵐ[P] fun ω => (rate p q z a (Z ω)).toReal := by
  obtain ⟨V,hV,eV⟩ := field_version (diff_meas hp) (diff_meas hq)
  refine ⟨fun a ω => (ENNReal.ofReal z * V (Z ω,a)).toReal, ?_, ?_⟩
  · exact (measurable_const.mul (hV.comp ((h.measurable.comp measurable_snd).prodMk
      measurable_fst))).ennreal_toReal
  · intro a
    filter_upwards [h.locallyFinite] with ω hω
    rw [eV _ hω]
    rfl

theorem rate_tilt_global (h : IsPair P Z ρ g) {s : Set (Space d)} (hs : MeasurableSet s)
    (hp : Measurable p) (hq : Measurable q) (hsp : ∀ x, p (-x) = p x) (hsq : ∀ x, q (-x) = q x)
    (hd : Resamples P Z s (volume.restrict s) (ENNReal.ofReal z)
      (field (diff p) (diff q)) (interaction (diff p) (diff q)))
    {L : Space d → Ω → ℝ} (he : ∀ a, L a =ᵐ[P] fun ω => (rate p q z a (Z ω)).toReal)
    {f : Space d → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ a, 0 ≤ f a)
    (hfs : ∀ a ∉ s, f a = 0) {t : ℝ} (ht : 0 < t) :
    (∫ ω, shot Z f ω * exp (-(t*shot Z f ω)) ∂P) =
    ∫ a, f a * exp (-(t*f a)) * (∫ ω, exp (-(t*shot Z f ω)) * L a ω ∂P) := by
  rw [tilt_real h hs hp hq hsp hsq hd hf hc hn hfs ht]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun a ha => by simp only [hfs a ha,zero_mul])]
  apply integral_congr_ae
  refine ae_of_all _ fun a => congrArg (fun u : ℝ => f a * exp (-(t*f a)) * u) ?_
  apply integral_congr_ae
  filter_upwards [he a] with ω hω
  rw [hω]

#print axioms measurable_rate
#print axioms rate_tilt_global
end Paper2.WindowGNZ
end
