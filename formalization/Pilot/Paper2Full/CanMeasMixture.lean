import Pilot.Paper2Full.CanMeasCount

/-! Mix the post-deletion measures over the exterior and the original count.
A single measure works for all nonnegative measurable tests. -/
open MeasureTheory Set Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  {d : ℕ} {p q : Space d → Space d → ℝ≥0∞}
  {Y Z : Ω → Measure (Space d)} {N : Ω → ℕ}

theorem delete_mixture (m : Measure (Space d)) [SigmaFinite m]
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hy : Measurable Y) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Y ω)) (hN : Measurable N) :
    ∃ σ : Measure (Measure (Space d)), ∀ F : Space d × Measure (Space d) → ℝ≥0∞, Measurable F →
      (∫⁻ ω, ∫⁻ a, ∫⁻ ξ, F (a,ξ) ∂countDelete m (field p q) (interaction p q) (Y ω) (N ω) ∂m ∂P) =
        ∫⁻ a, ∫⁻ ξ, F (a,ξ) ∂σ ∂m := by
  obtain ⟨D,hD,eD,hjoint⟩ := random_delete_version m hp hq hy hN
  refine ⟨P.bind D,?_⟩
  intro F hF
  let G := fun a ω => ∫⁻ ξ, F (a,ξ) ∂D ω
  have hG : Measurable (Function.uncurry G) := hjoint F hF
  calc
    _ = ∫⁻ ω, ∫⁻ a, G a ω ∂m ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hl] with ω hω
      unfold G
      rw [eD ω hω]
    _ = ∫⁻ a, ∫⁻ ω, G a ω ∂P ∂m :=
      (lintegral_lintegral_swap (μ:=m) (ν:=P) (f:=G) hG.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro a
      have hf : Measurable (fun ξ => F (a,ξ)) := hF.comp (measurable_const.prodMk measurable_id)
      exact (Measure.lintegral_bind hD.aemeasurable hf.aemeasurable).symm

theorem window_delete_mixture {s : Set (Space d)} (hs : MeasurableSet s)
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hz : Measurable Z) (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω)) (hN : Measurable N) :
    ∃ σ : Measure (Measure (Space d)), ∀ F : Space d × Measure (Space d) → ℝ≥0∞, Measurable F →
      (∫⁻ ω, ∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂countDelete (volume.restrict s) (field p q)
        (interaction p q) ((Z ω).restrict sᶜ) (N ω) ∂volume ∂P) =
        ∫⁻ a in s, ∫⁻ ξ, F (a,ξ) ∂σ := by
  have hy : Measurable (fun ω => (Z ω).restrict sᶜ) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp_rw [Measure.restrict_apply hB]
    exact (Measure.measurable_coe (hB.inter hs.compl)).comp hz
  have hout : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure ((Z ω).restrict sᶜ) := by
    filter_upwards [hl] with ω hω
    exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  exact delete_mixture (volume.restrict s) hp hq hy hout hN

#print axioms delete_mixture
#print axioms window_delete_mixture
end Paper2.Canonical
end
