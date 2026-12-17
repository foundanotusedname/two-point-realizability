import Pilot.Paper2Full.CanonicalFinite
import Pilot.Paper2Full.CanonicalDelete

/-! For almost every exterior configuration, almost every interior point has
both finite energy sums. The null set of configurations is independent of
the inserted point. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1700000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k g : Space d → ℝ} {p q : Space d → ℝ≥0∞}
  {s : Set (Space d)}

theorem exterior_of_site (h : IsPair P Z ρ g) (hp : Measurable p) (hS : MeasurableSet s)
    (hsite : ∀ a : Space d, ∀ᵐ ω ∂P, (∫⁻ y, p (a-y) ∂Z ω) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂volume.restrict s, (∫⁻ y, p (a-y) ∂(Z ω).restrict sᶜ) ≠ ∞ := by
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

  have hx : ∀ᵐ a ∂ν, ∀ᵐ ω ∂P, V (ω,a) ≠ ∞ := by
    refine ae_of_all _ fun a => ?_
    filter_upwards [h.locallyFinite,hsite a] with ω hω hi
    rw [e ω hω a]
    exact ne_top_of_le_ne_top hi (lintegral_mono' Measure.restrict_le_self (le_refl (fun y => p (a-y))))
  have hy : ∀ᵐ ω ∂P, ∀ᵐ a ∂ν, V (ω,a) ≠ ∞ :=
    (Measure.ae_ae_comm (μ:=P) (ν:=ν) (p:=fun ω a => V (ω,a) ≠ ∞) (hV (measurableSet_singleton ∞)).compl).mpr hx
  filter_upwards [h.locallyFinite,hy] with ω hω he
  filter_upwards [he] with a ha'
  exact (e ω hω a).symm.trans_ne ha'

theorem canonical_exterior (hr : 0 < ρ) (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    (hp : Measurable p) (hq : Measurable q) (hsym : ∀ a, p (-a) = p a)
    (hneg : (∫⁻ u, q u) ≠ ∞)
    (hu : ∀ R : ℝ, 0 < R → ∃ N, CanonicalUpdate P Z p q (cube d R) N) (hS : MeasurableSet s) :
    ∀ᵐ ω ∂P, (∀ᵐ a ∂volume.restrict s, (∫⁻ y, p (a-y) ∂(Z ω).restrict sᶜ) ≠ ∞) ∧
      (∀ᵐ a ∂volume.restrict s, (∫⁻ y, q (a-y) ∂(Z ω).restrict sᶜ) ≠ ∞) := by
  obtain ⟨_,_,he⟩ := canonical_finite hr ha hs hc hn hk h hp hq hsym hneg hu
  exact (exterior_of_site h hp hS (fun a => (he a).mono fun _ e => e.1)).and
    (exterior_of_site h hq hS (fun a => (he a).mono fun _ e => e.2))

#print axioms exterior_of_site
#print axioms canonical_exterior
end Paper2.Canonical
end
