import Pilot.Paper2Full.RadialFiniteWindow

/-! The limiting configuration is obtained as a pushforward. Integer
counts are deduced before pushing forward, without assuming a measurable
choice of the underlying countable set of points. -/
open MeasureTheory Set Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem simple_window_count {s : Set (Space d)} (hs : MeasurableSet s)
    {C : Set (Space d)} (hc : IsCompact C) (hin : s ⊆ C)
    {ξ : Measure (Space d)} (hl : IsLocallyFiniteMeasure ξ)
    (hx : ∃ S : Set (Space d), S.Countable ∧ ξ = Measure.count.restrict S) :
    ∃ n : ℕ, ξ s = (n:ℝ≥0∞) := by
  have hf : ξ s < ∞ := lt_of_le_of_lt (measure_mono hin) hc.measure_lt_top
  obtain ⟨S,_,he⟩ := hx
  rw [he,Measure.restrict_apply hs] at hf ⊢
  have hfin := Measure.count_apply_lt_top.mp hf
  exact ⟨hfin.toFinset.card,Measure.count_apply_finite _ hfin⟩

theorem mapped_window_counts (Q : Measure Ω) {Z : Ω → Measure (Space d)} (hm : Measurable Z)
    (hl : ∀ᵐ ω ∂Q, IsLocallyFiniteMeasure (Z ω))
    (hx : ∀ᵐ ω ∂Q, ∃ S : Set (Space d), S.Countable ∧ Z ω = Measure.count.restrict S)
    {s : Set (Space d)} (hs : MeasurableSet s) {C : Set (Space d)} (hc : IsCompact C) (hin : s ⊆ C) :
    (∀ᵐ ξ ∂Q.map Z, IsLocallyFiniteMeasure ξ) ∧ (∀ᵐ ξ ∂Q.map Z, ∃ n : ℕ, ξ s = (n:ℝ≥0∞)) := by
  refine ⟨(ae_map_iff hm.aemeasurable (window_local_locus d)).mpr hl,?_⟩
  rw [ae_map_iff hm.aemeasurable (measurable_count_locus hs)]
  filter_upwards [hl,hx] with ω hω hS
  exact simple_window_count hs hc hin hω hS

theorem mapped_radial_resamples (Q : Measure Ω) [IsProbabilityMeasure Q]
    {Z : Ω → Measure (Space d)} (hm : Measurable Z)
    (hl : ∀ᵐ ω ∂Q, IsLocallyFiniteMeasure (Z ω))
    (hx : ∀ᵐ ω ∂Q, ∃ S : Set (Space d), S.Countable ∧ Z ω = Measure.count.restrict S)
    {s : Set (Space d)} (hs : MeasurableSet s) {C : Set (Space d)} (hc : IsCompact C) (hin : s ⊆ C)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {z : ℝ≥0∞} (hz : z ≠ ∞)
    (h : ∀ G : Measure (Space d) → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂Q.map Z) = ∫⁻ a in s, ∫⁻ ξ,
        z * field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0) ξ a *
          G (ξ + Measure.dirac a) ∂Q.map Z) :
    Resamples (Q.map Z) id s (volume.restrict s) z
      (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)) (repulsion v) := by
  haveI : IsProbabilityMeasure (Q.map Z) := isProbabilityMeasure_map hm.aemeasurable
  haveI : IsFiniteMeasure (volume.restrict s) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hin) hc.measure_lt_top
  obtain ⟨h₁,h₂⟩ := mapped_window_counts Q hm hl hx hs hc hin
  exact radial_resamples _ hs volume hv hr hz h₁ h₂ h

#print axioms simple_window_count
#print axioms mapped_window_counts
#print axioms mapped_radial_resamples
end Paper2.Selection
end
