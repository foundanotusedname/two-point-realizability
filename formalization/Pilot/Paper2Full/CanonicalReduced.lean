import Pilot.Paper2Full.CanonicalErase
import Pilot.Paper2Full.CanonicalTransfer

/-! A test of the reduced configuration can be evaluated at the full
configuration by erasing the observed particle. For the reverse direction
we first transfer local finiteness to the common reference measure. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2100000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Measure (Space d)} {σ : Measure (Measure (Space d))} [SigmaFinite σ]
  {V : Space d × Measure (Space d) → ℝ}

theorem local_reference (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω)) : ∀ᵐ ξ ∂σ, IsLocallyFiniteMeasure ξ := by
  refine deletion_ae hv hi (local_domain d) hl ?_
  intro a ξ hξ
  haveI : IsLocallyFiniteMeasure (ξ + Measure.dirac a) := hξ
  exact Measure.isLocallyFiniteMeasure_of_le (show ξ ≤ ξ + Measure.dirac a from Measure.le_add_right le_rfl)

theorem reduced_insertion (hv : Measurable V)
    (hi : ∀ G : Space d × Measure (Space d) → ℝ≥0∞, Measurable G →
        (∫⁻ ω, ∫⁻ a, G (a,Z ω) ∂Z ω ∂P) =
          ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * G (a,ξ + Measure.dirac a) ∂σ)
    (hl : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (Z ω))
    {F : Space d × Measure (Space d) → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ ω, ∫⁻ a, F (a,eraseOne (a,Z ω)) ∂Z ω ∂P) =
      ∫⁻ a, ∫⁻ ξ, ENNReal.ofReal (Real.exp (-V (a,ξ))) * F (a,ξ) ∂σ := by
  have he := hi (fun z => F (z.1,eraseOne z)) (hf.comp (measurable_fst.prodMk (measurable_erase d)))
  refine he.trans (lintegral_congr fun a => lintegral_congr_ae ?_)
  filter_upwards [local_reference hv hi hl] with ξ hξ
  haveI : IsLocallyFiniteMeasure ξ := hξ
  rw [erase_insert a ξ]

theorem erase_simple {S : Set (Space d)} (hs : S.Countable) {μ : Measure (Space d)}
    (he : μ = Measure.count.restrict S) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ a ∂μ, eraseOne (a,μ) = μ.restrict ({a}ᶜ) := by
  have ha : ∀ᵐ a ∂μ, μ {a} = 1 := by
    rw [he]
    filter_upwards [ae_restrict_mem hs.measurableSet] with a ha
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr ha),Measure.count_singleton]
  filter_upwards [ha] with a ha'
  have hr : μ.restrict {a} = Measure.dirac a := by
    rw [Measure.restrict_singleton,ha',one_smul]
  have heq : μ.restrict ({a}ᶜ) + Measure.dirac a = μ := by
    rw [← hr,add_comm,Measure.restrict_add_restrict_compl (measurableSet_singleton _)]
  haveI : IsLocallyFiniteMeasure (μ.restrict ({a}ᶜ)) :=
    Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  exact (congrArg (fun ν => eraseOne (a,ν)) heq.symm).trans (erase_insert _ _)

#print axioms local_reference
#print axioms reduced_insertion
#print axioms erase_simple
end Paper2.Canonical
end
