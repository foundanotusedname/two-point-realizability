import Pilot.Paper2Full.RadialShiftReference
import Pilot.Paper2Full.BoltzmannCampbell

/-! A bounded-window DLR identity implies the exact weighted insertion
identity for a nonnegative measurable test of the entire configuration.
No assumption on the boundary of the Borel window is needed. -/
open MeasureTheory Set Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2200000
variable {d : ℕ}

theorem dlr_insertion {P : Measure (Measure (Space d))} [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    {s : Set (Space d)} (hs : MeasurableSet s) {z : ℝ≥0∞}
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (hd : Resamples P id s (volume.restrict s) z (rateField v) (repulsion v))
    {H : Measure (Space d) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ ξ, ξ s * H ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, proposal z v H a ξ ∂P := by
  let p (x y : Space d) := ENNReal.ofReal (v (x-y))
  let q (_ _ : Space d) : ℝ≥0∞ := 0
  have hp : Measurable (Function.uncurry p) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hq : Measurable (Function.uncurry q) := measurable_const
  have hsp (a b : Space d) : p a b = p b a := congrArg ENNReal.ofReal (hr _ _ (norm_sub_rev _ _))
  let G (a : Space d) (ξ : Measure (Space d)) := s.indicator (fun _ => H ξ) a
  have hg : Measurable (Function.uncurry G) := by
    have he : Function.uncurry G = (Prod.fst ⁻¹' s).indicator
        (fun x : Space d × Measure (Space d) => H x.2) := by
      funext ⟨a,ξ⟩
      by_cases h : a ∈ s <;> simp [Function.uncurry,G,h]
    rw [he]
    exact (hh.comp measurable_snd).indicator (measurable_fst hs)
  have h0 (a) (ha : a ∉ s) (ξ) : G a ξ = 0 := indicator_of_not_mem ha _
  have h := boltzmann_campbell (P:=P) (Z:=id) measurable_id hl hs hp hq hsp
    (fun _ _ => rfl) hd (G:=G) hg h0
  have he (ξ : Measure (Space d)) : (∫⁻ a, G a ξ ∂ξ) = ξ s * H ξ := by
    change (∫⁻ a, s.indicator (fun _ => H ξ) a ∂ξ) = _
    rw [lintegral_indicator hs,
      setLIntegral_const,mul_comm]
  refine Eq.trans (lintegral_congr (fun ξ => (he ξ).symm)) (h.trans ?_)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with a ha
  apply lintegral_congr
  intro ξ
  simp only [G,indicator_of_mem ha,id_eq]
  rfl

#print axioms dlr_insertion
end Paper2.Selection
end
