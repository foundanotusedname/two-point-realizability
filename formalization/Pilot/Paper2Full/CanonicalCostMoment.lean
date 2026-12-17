import Pilot.Paper2Full.CanonicalNegativeCost
import Pilot.Paper2Full.WeightedRate
import Pilot.Paper2Full.GibbsFiniteParts

/-! The cost in the canonical update is a joint observable of the two
configurations. On a genuine restriction it integrates exactly against
the second factorial moment, even for an infinite value at displacement zero. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {s : Set (Space d)} {q : Space d → ℝ≥0∞}
  {ρ : ℝ} {g : Space d → ℝ}

theorem cost_version (hq : Measurable q) :
    ∃ W : Measure (Space d) × Measure (Space d) → ℝ≥0∞, Measurable W ∧
      ∀ η ξ, IsLocallyFiniteMeasure η → IsLocallyFiniteMeasure ξ →
        W (η,ξ) = negativeCost (diff q) η ξ := by
  obtain ⟨U,hU,eU⟩ := off_version (diff_meas hq)
  obtain ⟨V,hV,eV⟩ := measurable_version (measurable_snd (α:=Space d) (β:=Measure (Space d)))
    (f:=fun z y => q (z.1-y)) (hq.comp (measurable_fst.fst.sub measurable_snd))
  obtain ⟨W,hW,eW⟩ := measurable_version
    (measurable_snd (α:=Measure (Space d)) (β:=Measure (Space d)))
    (f:=fun z x => U (x,z.2) + V (x,z.1))
    ((hU.comp (measurable_snd.prodMk measurable_fst.snd)).add
      (hV.comp (measurable_snd.prodMk measurable_fst.fst)))
  refine ⟨W,hW,fun η ξ hη hξ => ?_⟩
  rw [eW (η,ξ) hξ]
  apply lintegral_congr
  intro x
  refine congrArg₂ (· + ·) ((eU x ξ hξ).trans ?_) (eV (x,η) hη)
  apply lintegral_congr
  intro y
  by_cases hxy : x = y <;> simp [off,hxy]

theorem cost_restrict (μ : Measure (Space d)) (hs : MeasurableSet s) :
    negativeCost (diff q) (μ.restrict sᶜ) (μ.restrict s) =
      factorialTwo μ (fun a y => s.indicator (fun x => q (x-y)) a) := by
  let W := fun a y : Space d => if a = y then (0:ℝ≥0∞) else q (a-y)
  have he : factorialTwo μ (fun a y => s.indicator (fun x => q (x-y)) a) =
      ∫⁻ a, s.indicator (fun x => ∫⁻ y, W x y ∂μ) a ∂μ := by
    unfold factorialTwo
    apply lintegral_congr
    intro a
    by_cases ha : a ∈ s
    · rw [indicator_of_mem ha]
      apply lintegral_congr
      intro y
      by_cases hay : a = y
      · simp [W,hay]
      · simp [W,ha,hay]
    · simp [ha]
  rw [negativeCost,he,lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with a ha
  have hq' : (∫⁻ y, diff q a y ∂μ.restrict sᶜ) = ∫⁻ y, W a y ∂μ.restrict sᶜ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs.compl] with y hy
    have hne : a ≠ y := fun e => hy (e ▸ ha)
    simp [W,hne,diff]
  rw [hq']
  refine Eq.trans (b:=(∫⁻ y, W a y ∂μ.restrict s) + ∫⁻ y, W a y ∂μ.restrict sᶜ) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ rfl
    apply lintegral_congr
    intro y
    by_cases h : a = y <;> simp [h,W,diff]
  · rw [← lintegral_add_measure,Measure.restrict_add_restrict_compl hs]

theorem cost_expectation (h : IsPair P Z ρ g) (hq : Measurable q) (hs : MeasurableSet s) :
    (∫⁻ ω, negativeCost (diff q) ((Z ω).restrict sᶜ) ((Z ω).restrict s) ∂P) =
      volume s * (∫⁻ u, q u * ENNReal.ofReal (ρ^2 * g u)) := by
  simp_rw [cost_restrict _ hs]
  exact displacement_test h hq hs

#print axioms cost_version
#print axioms cost_restrict
#print axioms cost_expectation
end Paper2.Canonical
end
