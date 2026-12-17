import Pilot.Paper2Full.VoidCode

/-! Transfer from empty-cell laws to random-measure laws without assuming a
measurable ordering of the atoms. The two probability spaces may differ. -/
open MeasureTheory Set Paper3.PoissonCode Paper3.PoissonTransfer Paper3.PoissonSample Paper3.PoissonSweep
open scoped ENNReal
noncomputable section
namespace Paper2.Rare
variable {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem void_transfer_le {P : Measure Ω} {Q : Measure Ξ}
    {X : Ω → Measure E} {Y : Ξ → Measure E} (hx : Measurable X) (hy : Measurable Y)
    (ax : ∀ S, MeasurableSet S → AnalyticSet ((voidBits ∘ X) '' S))
    (ay : ∀ S, MeasurableSet S → AnalyticSet ((voidBits ∘ Y) '' S))
    (sx : ∀ᵐ ω ∂P, ∃ S : Set E, S.Finite ∧ X ω = Measure.count.restrict S)
    (sy : ∀ᵐ z ∂Q, ∃ S : Set E, S.Finite ∧ Y z = Measure.count.restrict S)
    (he : P.map (voidBits ∘ X) = Q.map (voidBits ∘ Y)) {A : Set (Measure E)}
    (ha : MeasurableSet A) : P (X ⁻¹' A) ≤ Q (Y ⁻¹' A) := by
  obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp sx)
  obtain ⟨M,hM,hMm,hMz⟩ := exists_measurable_superset_of_null (ae_iff.mp sy)
  have hn : ∀ᵐ ω ∂P, ω ∉ N := by simpa [ae_iff] using hNz
  have hm : ∀ᵐ z ∂Q, z ∉ M := by simpa [ae_iff] using hMz
  have hd : Disjoint ((voidBits ∘ X) '' ((X ⁻¹' A) ∩ Nᶜ))
      ((voidBits ∘ Y) '' ((Y ⁻¹' A)ᶜ ∩ Mᶜ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨ω,⟨ho,hw⟩,rfl⟩ ⟨z,⟨hz,ht⟩,eq⟩
    have heq : X ω = Y z := voidBits_determine (by_contra fun h => hw (hN h))
      (by_contra fun h => ht (hM h)) eq.symm
    exact hz (show Y z ∈ A from heq ▸ (show X ω ∈ A from ho))
  obtain ⟨U,hu,hd',hu'⟩ := (ax _ ((hx ha).inter hNm.compl)).measurablySeparable
    (ay _ ((hy ha).compl.inter hMm.compl)) hd
  calc
    _ ≤ P ((voidBits ∘ X) ⁻¹' U) := measure_mono_ae (hn.mono fun ω hw ho => hu ⟨ω,⟨ho,hw⟩,rfl⟩)
    _ = Q ((voidBits ∘ Y) ⁻¹' U) := by
      rw [← Measure.map_apply (voidBits_meas.comp hx) hu',he,Measure.map_apply (voidBits_meas.comp hy) hu']
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [hm] with z hz h
      exact by_contra fun hn' => Set.disjoint_left.mp hd' ⟨z,⟨hn',hz⟩,rfl⟩ h

variable {D : Type} [MeasurableSpace D] [Nonempty D] [StandardBorelSpace D]

theorem void_transfer [Nonempty E] [StandardBorelSpace E]
    {P : Measure (Table D)} {Q : Measure (Batch E)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Table D → Measure E} {Y : Batch E → Measure E} (hx : Measurable X) (hy : Measurable Y)
    (sx : ∀ᵐ ω ∂P, ∃ S : Set E, S.Finite ∧ X ω = Measure.count.restrict S)
    (sy : ∀ᵐ z ∂Q, ∃ S : Set E, S.Finite ∧ Y z = Measure.count.restrict S)
    (he : ∀ A, MeasurableSet A → P {ω | X ω A = 0} = Q {z | Y z A = 0}) : P.map X = Q.map Y := by
  have ax : ∀ S, MeasurableSet S → AnalyticSet ((voidBits ∘ X) '' S) :=
    fun _ hs => analytic_image hs (voidBits_meas.comp hx)
  have ay : ∀ S, MeasurableSet S → AnalyticSet ((voidBits ∘ Y) '' S) := by
    intro S hs
    have h := (decode_meas hs).analyticSet_image ((voidBits_meas.comp hy).comp decode_meas)
    rwa [Set.image_comp,Set.image_preimage_eq S decode_surj] at h
  have hl := voidBits_law hx hy he
  ext A ha
  rw [Measure.map_apply hx ha,Measure.map_apply hy ha]
  exact le_antisymm (void_transfer_le hx hy ax ay sx sy hl ha)
    (void_transfer_le hy hx ay ax sy sx hl.symm ha)

#print axioms void_transfer_le
#print axioms void_transfer
end Paper2.Rare
end
