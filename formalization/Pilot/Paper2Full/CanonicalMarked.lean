import Pilot.Paper2Full.CanonicalSpecification
import Pilot.Paper2Full.WindowCampbell

/-! The mark is integrated against the observed counting measure inside the
window. In ordered coordinates this is a sum over all indices. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1800000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {p q : Space d → ℝ≥0∞} {s : Set (Space d)} {N : Ω → ℕ}
  {G : Space d × Measure (Space d) → ℝ≥0∞}

theorem fill_mark (hG : Measurable G) (η : Measure (Space d)) {n : ℕ} (x : Fin n → Space d) :
    (∫⁻ a, G (a,fill η x) ∂fill 0 x) = ∑ i, G (x i,fill η x) := by
  have hm : Measurable (fun a => G (a,fill η x)) := hG.comp (measurable_id.prodMk measurable_const)
  rw [show fill 0 x = ∑ i, Measure.dirac (x i) by rw [fill,zero_add],lintegral_finset_sum_measure]
  exact Finset.sum_congr rfl fun _ _ => lintegral_dirac' _ hm

theorem marked_specification (hu : Specification P Z p q s N) (hs : MeasurableSet s)
    (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω)) (hG : Measurable G) :
    (∫⁻ ω, ∫⁻ a in s, G (a,Z ω) ∂Z ω ∂P) =
    ∫⁻ ω, ∫⁻ x, ∑ i, G (x i,fill ((Z ω).restrict sᶜ) x)
      ∂countLaw (volume.restrict s)
        (field (fun a b => p (a-b)) (fun a b => q (a-b)) ((Z ω).restrict sᶜ))
        (interaction (fun a b => p (a-b)) (fun a b => q (a-b))) (N ω) ∂P := by
  obtain ⟨H,hH,eH⟩ := measurable_version
    (Z:=fun z : Measure (Space d) × Measure (Space d) => z.2) measurable_snd
    (f:=fun z a => G (a,z.1)) (hG.comp (measurable_snd.prodMk measurable_fst.fst))
  have he := hu.full hs (H:=fun ξ _ β => H (ξ,β)) (hH.comp (measurable_fst.prodMk measurable_snd.snd))
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hl] with ω hω
    haveI : IsLocallyFiniteMeasure (Z ω) := hω
    exact (eH (Z ω,(Z ω).restrict s) (Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self)).symm
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro x
  exact (eH (fill ((Z ω).restrict sᶜ) x,fill 0 x) (fill_finite (by infer_instance) x)).trans
    (fill_mark hG _ x)

#print axioms fill_mark
#print axioms marked_specification
end Paper2.Canonical
end
