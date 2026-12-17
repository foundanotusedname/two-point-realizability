import Pilot.Paper2Full.CanonicalExterior
import Pilot.Paper2Full.RandomIntegral

/-! Fubini for the spatial positive field of the exterior configuration. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1900000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ} {p : Space d → ℝ≥0∞}

theorem infinite_exterior_ae (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hi : (∫⁻ u, min (p u) 1) = ∞)
    {s : Set (Space d)} (hS : MeasurableSet s) (hv : volume s < ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂volume.restrict s, (∫⁻ y, p (a-y) ∂(Z ω).restrict sᶜ) = ∞ := by
  let ν := (volume : Measure (Space d)).restrict s
  let f := fun (t : Ω × Space d) (y : Space d) => sᶜ.indicator (fun x => p (t.2-x)) y
  have hm : Measurable (Function.uncurry f) := by
    have hu : Measurable (fun t : (Ω × Space d) × Space d => p (t.1.2-t.2)) :=
      hp.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
    have he : Function.uncurry f = (Prod.snd ⁻¹' sᶜ).indicator (fun t => p (t.1.2-t.2)) := by
      funext t
      by_cases ht : t.2 ∈ sᶜ
      · rw [indicator_of_mem (show t ∈ Prod.snd ⁻¹' sᶜ from ht)]
        simp only [Function.uncurry,f,indicator_of_mem ht]
      · rw [indicator_of_not_mem (show t ∉ Prod.snd ⁻¹' sᶜ from ht)]
        simp only [Function.uncurry,f,indicator_of_not_mem ht]
    rw [he]
    exact hu.indicator (measurable_snd hS.compl)
  obtain ⟨V,hV,eV⟩ := measurable_version (h.measurable.comp (measurable_fst (β:=Space d))) (f:=f) hm
  have e (ω : Ω) (hω : IsLocallyFiniteMeasure (Z ω)) (a : Space d) :
      V (ω,a) = ∫⁻ y, p (a-y) ∂(Z ω).restrict sᶜ := by
    rw [eV (ω,a) hω]
    exact lintegral_indicator hS.compl (fun y => p (a-y))

  have hx : ∀ᵐ a ∂ν, ∀ᵐ ω ∂P, V (ω,a) = ∞ := by
    refine ae_of_all _ fun a => ?_
    filter_upwards [h.locallyFinite,outside_infinite hr ha hs hc hn hk h hp hi hS hv a] with ω hω he
    exact (e ω hω a).trans he
  have hy : ∀ᵐ ω ∂P, ∀ᵐ a ∂ν, V (ω,a) = ∞ := by
    apply (Measure.ae_ae_comm (μ:=P) (ν:=ν) (p:=fun ω a => V (ω,a) = ∞) (hV (measurableSet_singleton ∞))).mpr
    exact hx
  filter_upwards [h.locallyFinite,hy] with ω hω he
  filter_upwards [he] with a ha'
  exact (e ω hω a).symm.trans ha'

#print axioms infinite_exterior_ae
end Paper2.Canonical
end
