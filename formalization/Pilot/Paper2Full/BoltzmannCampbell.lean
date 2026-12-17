import Pilot.Paper2Full.WindowCampbell
import Pilot.Paper2Full.WindowWeight

/-! Local GNZ directly from Gibbs resampling, with the two parts of
the interaction summed against the actual configuration. -/
open MeasureTheory Set Paper2.PairProcess Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {p q : Space d → Space d → ℝ≥0∞}

theorem field_version (hp : Measurable (Function.uncurry p))
    (hq : Measurable (Function.uncurry q)) :
    ∃ V : Measure (Space d) × Space d → ℝ≥0∞, Measurable V ∧
      ∀ ξ, IsLocallyFiniteMeasure ξ → ∀ a, V (ξ,a) = field p q ξ a := by
  obtain ⟨A,hA,eA⟩ := measurable_version (measurable_fst (α:=Measure (Space d)) (β:=Space d))
    (f:=fun t x => p t.2 x) (hp.comp (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨B,hB,eB⟩ := measurable_version (measurable_fst (α:=Measure (Space d)) (β:=Space d))
    (f:=fun t x => q t.2 x) (hq.comp (measurable_fst.snd.prodMk measurable_snd))
  refine ⟨fun t => factor (A t) (B t),factor_meas.comp (hA.prodMk hB),?_⟩
  intro ξ hξ a
  change factor (A (ξ,a)) (B (ξ,a)) = _
  rw [eA (ξ,a) hξ,eB (ξ,a) hξ]
  rfl

theorem boltzmann_campbell {P : Measure Ω} [SFinite P] {Z : Ω → Measure (Space d)}
    (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    {s : Set (Space d)} (hs : MeasurableSet s) {z : ℝ≥0∞}
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a)
    (hd : Resamples P Z s (volume.restrict s) z (field p q) (interaction p q))
    {G : Space d → Measure (Space d) → ℝ≥0∞} (hg : Measurable (Function.uncurry G))
    (h0 : ∀ a ∉ s, ∀ ξ, G a ξ = 0) :
    (∫⁻ ω, ∫⁻ a, G a (Z ω) ∂Z ω ∂P) =
      ∫⁻ a in s, ∫⁻ ω, z * field p q (Z ω) a * G a (Z ω + Measure.dirac a) ∂P := by
  apply campbell hz hl hs hd (field_version hp hq) (field_split hp hq)
    (factor_meas.comp (hp.prodMk hq)) _ hg h0
  intro a b
  unfold interaction
  rw [hsp a b,hsq a b]

/-- Testing the mean insertion rate on every measurable subset of the box. -/
theorem rate_test {P : Measure Ω} [SFinite P] {Z : Ω → Measure (Space d)}
    (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    {s : Set (Space d)} (hs : MeasurableSet s) {z : ℝ≥0∞}
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a)
    (hd : Resamples P Z s (volume.restrict s) z (field p q) (interaction p q))
    {b : Set (Space d)} (hb : MeasurableSet b) (hbs : b ⊆ s) :
    (∫⁻ ω, Z ω b ∂P) = ∫⁻ a in b, ∫⁻ ω, z * field p q (Z ω) a ∂P := by
  let G (a : Space d) (_ : Measure (Space d)) := b.indicator (fun _ => (1 : ℝ≥0∞)) a
  have hg : Measurable (Function.uncurry G) := (measurable_const.indicator hb).comp measurable_fst
  have h0 : ∀ a ∉ s, ∀ ξ, G a ξ = 0 := by
    intro a ha ξ
    have hb' : a ∉ b := fun h => ha (hbs h)
    simp [G,hb']
  have h := boltzmann_campbell hz hl hs hp hq hsp hsq hd hg h0
  have he (a : Space d) : (∫⁻ ω, z * field p q (Z ω) a * G a (Z ω + Measure.dirac a) ∂P) =
      b.indicator (fun x => ∫⁻ ω, z * field p q (Z ω) x ∂P) a := by
    by_cases ha : a ∈ b <;> simp [G,ha]
  simp_rw [he] at h
  rw [lintegral_indicator hb,Measure.restrict_restrict hb,inter_eq_left.mpr hbs] at h
  simpa only [G,lintegral_indicator hb,setLIntegral_one] using h

#print axioms field_version
#print axioms boltzmann_campbell
#print axioms rate_test
end Paper2.WindowGNZ
end
