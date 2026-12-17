import Pilot.Paper2Full.WindowResample

/-! Transport a resampling identity along an almost everywhere split quotient.
The two inequalities for lower integrals suffice even when the exterior
average is given only as a pointwise function of the raw measure. -/
open MeasureTheory Set Paper2.WindowGNZ Paper2.FiniteGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.Period
variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
  {P : Measure (Measure E)} {B : Measure Ω} {Z : Ω → Measure E}

theorem section_lintegral (hb : B.map Z = P) {J : Measure E → Ω}
    (hj : P.map J = B) (he : Z ∘ J =ᵐ[P] id) (F : Measure E → ℝ≥0∞) :
    (∫⁻ u, F (Z u) ∂B) = ∫⁻ ξ, F ξ ∂P := by
  apply le_antisymm
  · calc
      _ = ∫⁻ u, F (Z u) ∂P.map J := by rw [hj]
      _ ≤ ∫⁻ ξ, F (Z (J ξ)) ∂P := lintegral_map_le (fun u => F (Z u)) J
      _ = _ := lintegral_congr_ae (he.mono fun _ h => congrArg F h)
  · calc
      _ = ∫⁻ ξ, F ξ ∂B.map Z := by rw [hb]
      _ ≤ _ := lintegral_map_le F Z

theorem section_resamples (hm : Measurable Z) (hb : B.map Z = P) {J : Measure E → Ω}
    (hj : P.map J = B) (he : Z ∘ J =ᵐ[P] id)
    {s : Set E} {μ : Measure E} {z : ℝ≥0∞}
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hd : Resamples P id s μ z U K) : Resamples B Z s μ z U K := by
  constructor
  · have ht := hd.1
    rw [← hb] at ht
    exact (Measure.tendsto_ae_map hm.aemeasurable).eventually ht
  · intro H hH
    refine (section_lintegral hb hj he H).trans ((hd.2 H hH).trans ?_)
    exact (section_lintegral hb hj he (fun ξ => Paper2.FiniteGNZ.average μ z (U (ξ.restrict sᶜ)) K
      (fun _ x => H (fill (ξ.restrict sᶜ) x)))).symm

#print axioms section_lintegral
#print axioms section_resamples
end Paper2.Period
