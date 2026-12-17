import Pilot.Paper2Full.SaturationSupport

/-! Compactness gives uniform bounds and attained extrema of the phase
expectation for every function continuous on the parameterized orbit. -/
open TopologicalSpace Set Matrix Filter Metric MeasureTheory Paper2.Period
open scoped Topology Classical
noncomputable section
namespace Paper2.Saturation
set_option maxHeartbeats 2000000
variable {d m : ℕ} {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}
  {F : Set (Fin d → ℝ) → ℝ}

theorem continuous_phaseMean
    (hc : ContinuousOn (fun z => F (orbitAt V z)) (params d)) :
    ContinuousOn (phaseMean F V) (rotations d) := by
  obtain ⟨M,hM⟩ := (params_compact d).exists_bound_of_continuousOn hc
  let μ := (volume : Measure (Fin d → ℝ)).restrict (Icc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by
    rw [show μ = volume.restrict (Icc 0 1) from rfl,Measure.restrict_apply_univ,unit_cube_mass]⟩
  let g := fun (Q : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) => F (orbitAt V (Q,u))
  letI : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))
  intro Q hQ
  refine continuousWithinAt_of_dominated (μ:=μ) (F:=g) (bound:=fun _ => M) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with R hR
    have ht : ContinuousOn (g R) (Icc 0 1) := hc.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨hR,hu⟩)
    exact ht.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [self_mem_nhdsWithin] with R hR
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0 : Fin d → ℝ) 1) measurableSet_Icc]
      with u hu
    exact hM (R,u) ⟨hR,hu⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (0 : Fin d → ℝ) 1) measurableSet_Icc]
      with u hu
    have ht : ContinuousOn (fun R => g R u) (rotations d) := hc.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hR => ⟨hR,hu⟩)
    exact ht Q hQ

theorem phase_extrema (hc : ContinuousOn (fun z => F (orbitAt V z)) (params d)) :
    ∃ A ∈ rotations d, ∃ B ∈ rotations d,
      ∀ Q ∈ rotations d, phaseMean F V Q ∈ Icc (phaseMean F V A) (phaseMean F V B) := by
  have hn : (rotations d).Nonempty := ⟨1,by simp [rotations]⟩
  obtain ⟨A,hA,ha⟩ := (rotations_compact d).exists_isMinOn hn (continuous_phaseMean hc)
  obtain ⟨B,hB,hb⟩ := (rotations_compact d).exists_isMaxOn hn (continuous_phaseMean hc)
  exact ⟨A,hA,B,hB,fun _ hQ => ⟨ha hQ,hb hQ⟩⟩

def record (X : Set (Fin d → ℝ)) : ℕ → ℝ := fun i => probe X (denseSeq (Fin d → ℝ) i)

theorem record_orbit (hv : generic V) :
    ContinuousOn (fun z => record (orbitAt V z)) (params d) :=
  continuousOn_pi.mpr fun _ => probe_orbit hv _

theorem record_injective [Nonempty (Fin d)] (hv : generic V)
    {z w : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)} (hz : z ∈ params d) (hw : w ∈ params d)
    (he : record (orbitAt V z) = record (orbitAt V w)) : orbitAt V z = orbitAt V w := by
  have hp : probe (orbitAt V z) = probe (orbitAt V w) :=
    (denseRange_denseSeq (Fin d → ℝ)).equalizer (continuous_probe _) (continuous_probe _) he
  have hz' : IsClosed (orbitAt V z) := supported_closed hv (copy_supported V hz.1 _)
  have hw' : IsClosed (orbitAt V w) := supported_closed hv (copy_supported V hw.1 _)
  ext x
  rw [← probe_zero hz',← probe_zero hw',hp]

def records (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ) :=
  (fun z => record (orbitAt V z)) '' params d

def readRecord (V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ)
    (F : Set (Fin d → ℝ) → ℝ) (u : ℕ → ℝ) :=
  if h : u ∈ records V then F (orbitAt V (Classical.choose h)) else 0

theorem readRecord_eq [Nonempty (Fin d)] (hv : generic V) (F : Set (Fin d → ℝ) → ℝ)
    {z : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)} (hz : z ∈ params d) :
    readRecord V F (record (orbitAt V z)) = F (orbitAt V z) := by
  have h : record (orbitAt V z) ∈ records V := ⟨z,hz,rfl⟩
  rw [readRecord,dif_pos h]
  exact congrArg F (record_injective hv (Classical.choose_spec h).1 hz (Classical.choose_spec h).2)

theorem readRecord_measurable [Nonempty (Fin d)] (hv : generic V)
    (hc : ContinuousOn (fun z => F (orbitAt V z)) (params d)) : Measurable (readRecord V F) := by
  have hk := params_compact d
  have hr : IsCompact (records V) := hk.image_of_continuousOn (record_orbit hv)
  apply measurable_of_Iio
  intro a
  let K := params d ∩ (fun z => F (orbitAt V z)) ⁻¹' Ici a
  have hK : IsCompact K := hk.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_Ici) inter_subset_left
  let L := (fun z => record (orbitAt V z)) '' K
  have hL : IsCompact L := hK.image_of_continuousOn ((record_orbit hv).mono inter_subset_left)
  have he : readRecord V F ⁻¹' Iio a = (L ∪ ((records V)ᶜ ∩ {u | a ≤ (0:ℝ)}))ᶜ := by
    ext u
    have hm : a ≤ readRecord V F u ↔ u ∈ L ∨ (u ∉ records V ∧ a ≤ 0) := by
      constructor
      · intro h
        by_cases hu : u ∈ records V
        · obtain ⟨z,hz,rfl⟩ := hu
          rw [readRecord_eq hv F hz] at h
          exact Or.inl ⟨z,⟨hz,h⟩,rfl⟩
        · rw [readRecord,dif_neg hu] at h
          exact Or.inr ⟨hu,h⟩
      · rintro (⟨z,⟨hz,h⟩,rfl⟩ | ⟨hu,h⟩)
        · rw [readRecord_eq hv F hz]
          exact h
        · rw [readRecord,dif_neg hu]
          exact h
    simp only [mem_preimage,mem_Iio,← not_le,hm,mem_compl_iff,mem_union,mem_inter_iff,mem_setOf_eq]
  rw [he]
  have hconst : MeasurableSet {u : ℕ → ℝ | a ≤ (0:ℝ)} := by
    by_cases h : a ≤ 0 <;> simp [h]
  exact (hL.isClosed.measurableSet.union (hr.isClosed.measurableSet.compl.inter hconst)).compl

#print axioms continuous_phaseMean
#print axioms phase_extrema
#print axioms record_orbit
#print axioms record_injective
#print axioms readRecord_eq
#print axioms readRecord_measurable
end Paper2.Saturation
end
