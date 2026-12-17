import Pilot.Paper2Full.WindowRate
import Pilot.Paper2Full.CrossMoment

/-! Testing insertion against a second particle, omitting the particle just
inserted. The observable uses a jointly measurable representative on all
locally finite configurations. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {z : ℝ≥0∞}
  {p q r : Space d → Space d → ℝ≥0∞}

def off (r : Space d → Space d → ℝ≥0∞) (a y : Space d) := if a = y then 0 else r a y

theorem off_meas (hr : Measurable (Function.uncurry r)) :
    Measurable (Function.uncurry (off r)) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const hr

theorem off_version (hr : Measurable (Function.uncurry r)) :
    ∃ V : Space d × Measure (Space d) → ℝ≥0∞, Measurable V ∧
      ∀ a ξ, IsLocallyFiniteMeasure ξ → V (a,ξ) = ∫⁻ y, off r a y ∂ξ := by
  obtain ⟨V,hV,eV⟩ := measurable_version (measurable_snd (α:=Space d) (β:=Measure (Space d)))
    (f:=fun t y => off r t.1 y) ((off_meas hr).comp (measurable_fst.fst.prodMk measurable_snd))
  exact ⟨V,hV,fun a ξ hξ => eV (a,ξ) hξ⟩

theorem add_point_finite (a : Space d) {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ) :
    IsLocallyFiniteMeasure (ξ + Measure.dirac a) := by
  simpa [fill] using fill_finite hl (fun _ : Fin 1 => a)

theorem off_diagonal_test (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    (hs : MeasurableSet s) (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a)
    (hd : Resamples P Z s (volume.restrict s) z (field p q) (interaction p q))
    (hr : Measurable (Function.uncurry r)) {b : Set (Space d)} (hb : MeasurableSet b) (hbs : b ⊆ s) :
    (∫⁻ ω, factorialTwo (Z ω) (fun a y => b.indicator (fun x => r x y) a) ∂P) =
    ∫⁻ a in b, ∫⁻ ω, z * field p q (Z ω) a * (∫⁻ y, off r a y ∂Z ω) ∂P := by
  obtain ⟨V,hV,eV⟩ := off_version hr
  let G (a : Space d) (ξ : Measure (Space d)) := b.indicator (fun x => V (x,ξ)) a
  have hg : Measurable (Function.uncurry G) := hV.indicator (measurable_fst hb)
  have h0 : ∀ a ∉ s, ∀ ξ, G a ξ = 0 := by
    intro a ha ξ
    have hb' : a ∉ b := fun h => ha (hbs h)
    simp [G,hb']
  refine Eq.trans ?_ ((boltzmann_campbell hz hl hs hp hq hsp hsq hd hg h0).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hl] with ω hω
    unfold factorialTwo
    apply lintegral_congr
    intro a
    by_cases ha : a ∈ b
    · simp only [G,indicator_of_mem ha,eV _ _ hω,off]
    · simp [G,ha]
  · let W (a : Space d) := ∫⁻ ω, z * field p q (Z ω) a * (∫⁻ y, off r a y ∂Z ω) ∂P
    refine Eq.trans (b:=∫⁻ a in s, b.indicator W a) ?_ ?_
    · apply lintegral_congr
      intro a
      by_cases ha : a ∈ b
      · rw [indicator_of_mem ha]
        unfold W
        apply lintegral_congr_ae
        filter_upwards [hl] with ω hω
        unfold G
        rw [indicator_of_mem ha,eV _ _ (add_point_finite a hω),lintegral_add_measure,lintegral_dirac]
        simp [off]
      · simp [G,ha]
    · rw [lintegral_indicator hb,Measure.restrict_restrict hb,inter_eq_left.mpr hbs]

omit [SFinite P] in
theorem no_fixed_site [NeZero d] (hz : Measurable Z) {ρ : ℝ}
    (hρ : ∀ b, MeasurableSet b → (∫⁻ ω, Z ω b ∂P) = volume b * ENNReal.ofReal ρ)
    (a : Space d) : ∀ᵐ ω ∂P, Z ω {a} = 0 := by
  have hm : Measurable (fun ω => Z ω {a}) := (Measure.measurable_coe (measurableSet_singleton a)).comp hz
  apply (lintegral_eq_zero_iff hm).mp
  rw [hρ _ (measurableSet_singleton _),measure_singleton,zero_mul]

theorem off_eq {a : Space d} {ξ : Measure (Space d)} (ha : ξ {a} = 0)
    (r : Space d → Space d → ℝ≥0∞) : (∫⁻ y, off r a y ∂ξ) = ∫⁻ y, r a y ∂ξ := by
  apply lintegral_congr_ae
  have h : ∀ᵐ y ∂ξ, y ≠ a := by simpa [ae_iff] using ha
  filter_upwards [h] with y hy
  simp [off,Ne.symm hy]

#print axioms off_meas
#print axioms off_version
#print axioms add_point_finite
#print axioms off_diagonal_test
#print axioms no_fixed_site
#print axioms off_eq
end Paper2.WindowGNZ
end
