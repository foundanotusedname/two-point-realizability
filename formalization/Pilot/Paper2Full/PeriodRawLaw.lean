import Pilot.Paper2Full.PeriodVagueLimit

/-!
# Weak convergence of pushforward laws from arbitrary probability spaces

The approximating sample spaces are allowed to depend on the index.
-/

open MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2200000
variable {d : ℕ} [MeasurableSpace (LocalConfig d)] [OpensMeasurableSpace (LocalConfig d)]

theorem weak_from_random_configurations {Ω : Type} [MeasurableSpace Ω]
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]
    (P : ProbabilityMeasure Ω) (Q : ∀ n, ProbabilityMeasure (Ξ n))
    (X : Ω → LocalConfig d) (Y : ∀ n, Ξ n → LocalConfig d)
    (hx : Measurable X) (hy : ∀ n, Measurable (Y n))
    (h : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ z, Real.exp (-localIntegral (Y n z) f) ∂(Q n : Measure (Ξ n))) atTop
        (𝓝 (∫ z, Real.exp (-localIntegral (X z) f) ∂(P : Measure Ω)))) :
    Tendsto (fun n => (Q n).map (hy n).aemeasurable) atTop (𝓝 (P.map hx.aemeasurable)) := by
  have he : Continuous (signedCoordinates (d := d)) := continuous_induced_dom
  apply weak_from_laplace
  intro f hc hs hn
  have hf : Continuous (fun ξ : LocalConfig d => localIntegral ξ f) :=
    (continuous_apply (⟨f,hc,hs⟩ : SignedTest d)).comp he
  have hm : Measurable (fun ξ : LocalConfig d => Real.exp (-localIntegral ξ f)) :=
    hf.neg.rexp.measurable
  have heq {A : Type} [MeasurableSpace A] (p : ProbabilityMeasure A) {Z : A → LocalConfig d}
      (hz : Measurable Z) :
      (∫ ξ, Real.exp (-localIntegral ξ f) ∂(p.map hz.aemeasurable : Measure (LocalConfig d))) =
      ∫ z, Real.exp (-localIntegral (Z z) f) ∂(p : Measure A) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hz.aemeasurable hm.aestronglyMeasurable
  have hl := h f hc hs hn
  rw [← heq P hx] at hl
  exact hl.congr' (Eventually.of_forall fun n => (heq (Q n) (hy n)).symm)

#print axioms weak_from_random_configurations

end Paper2.Period
