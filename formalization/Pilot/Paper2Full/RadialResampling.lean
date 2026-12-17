import Pilot.Paper2Full.RadialExteriorSum

/-! Local insertion determines the full Gibbs update. The count is allowed
to be unbounded. No law of the exterior or empty sector is specified. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3400000
variable {E : Type} [MeasurableSpace E]

theorem partition_family_meas (μ : Measure E) [SigmaFinite μ] (z : ℝ≥0∞)
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K)) :
    Measurable (fun η => partition μ z (U η) K) :=
  Measurable.ennreal_tsum fun n => measurable_const.mul
    ((Canonical.weight_family_meas hm hk n).lintegral_prod_right' (ν:=tuples μ n))

theorem resamples_of_insertion (P : Measure (Measure E)) [IsFiniteMeasure P]
    {s : Set E} (hs : MeasurableSet s) (μ : Measure E) [SigmaFinite μ]
    [IsFiniteMeasure (μ.restrict s)]
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    (hsym : ∀ a b, K a b = K b a)
    (hu : ∀ (η : Measure E) (k : ℕ) (x : Fin k → E) a, U (fill η x) a = insertion (U η) K a x)
    (bu : ∀ η a, U η a ≤ 1) (bk : ∀ a b, K a b ≤ 1)
    {z : ℝ≥0∞} (hz : z ≠ ∞) (hp : ∀ᵐ ξ ∂P, ∃ n : ℕ, ξ s = (n:ℝ≥0∞))
    (h : ∀ G : Measure E → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, z * U ξ a * G (ξ + Measure.dirac a) ∂P ∂μ) :
    Resamples P id s (μ.restrict s) z U K := by
  let Z (η : Measure E) := partition (μ.restrict s) z (U η) K
  have hpos (η : Measure E) : Z η ≠ 0 := (partition_pos _ _ _ _).ne'
  have hfin (η : Measure E) : Z η ≠ ∞ := partition_ne_top _ hz (bu η) bk
  have hmZ : Measurable Z := partition_family_meas _ _ hm hk
  have hex (G : Measure E → ℝ≥0∞) (hG : Measurable G) :
      (∫⁻ ξ, G (ξ.restrict sᶜ) ∂P) = ∫⁻ ξ in {η : Measure E | η s = 0},
        Z (ξ.restrict sᶜ) * G (ξ.restrict sᶜ) ∂P := by
    have hg : Measurable (fun ξ : Measure E => G (ξ.restrict sᶜ)) := hG.comp (exterior_map_meas hs)
    rw [sum_expansion P hs μ hm hk hsym hu hz hp h hg,sector_zero_integral P hs]
    apply lintegral_congr
    intro ξ
    rw [fullWeight_exterior μ hs z hm hk G,Measure.restrict_restrict hs.compl,inter_self]
  refine ⟨ae_of_all _ fun ξ => hfin _,?_⟩
  intro H hh
  exact (sum_expansion P hs μ hm hk hsym hu hz hp h hh).trans
    (empty_normalization P hs hmZ hpos hfin hex (fullWeight_meas _ _ hm hk hh))

#print axioms partition_family_meas
#print axioms resamples_of_insertion
end Paper2.Selection
end
