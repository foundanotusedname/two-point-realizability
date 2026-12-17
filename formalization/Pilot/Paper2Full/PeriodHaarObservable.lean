import Pilot.Paper2Full.PeriodHaarTransport

/-!
# Joint measurability of the observations of the rotated sample

Every orientation uses a common compact window. Local finiteness makes it
possible to use one finite tuple sum for the entire compact group, with
no need for an ordering of points measurable in the original sample.
-/

open Set MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2100000
variable {d k Ω : Type} [Fintype d] [DecidableEq d] [Fintype k]

theorem rotated_observable_continuous (X : Set (d → ℝ))
    (hx : ∀ C : Set (d → ℝ), IsCompact C → (X ∩ C).Finite)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun Q => observable (rotated f Q) X) := by
  classical
  obtain ⟨K,hK,hz⟩ := rotated_support hs
  let S : Set (d → ℝ) := ⋃ i : k, (fun y : k → d → ℝ => y i) '' K
  have hS : IsCompact S := isCompact_iUnion fun i => hK.image (continuous_apply i)
  let W := (hx S hS).toFinset
  let B := Finset.univ.image (fun y : k → ↥W => fun i => (y i).val)
  let F (Q : Orientation d) (y : k → d → ℝ) :=
    if Function.Injective y ∧ (∀ i, y i ∈ X) then rotated f Q y else 0
  have he (Q : Orientation d) : observable (rotated f Q) X = ∑ y ∈ B, F Q y := by
    change (∑' y, F Q y) = _
    apply tsum_eq_sum
    intro y hy
    unfold F
    split_ifs with h
    · apply hz Q y
      intro hyK
      have hm (i : k) : y i ∈ W := (hx S hS).mem_toFinset.mpr
        ⟨h.2 i,mem_iUnion.mpr ⟨i,_,hyK,rfl⟩⟩
      exact hy (Finset.mem_image.mpr ⟨fun i => ⟨y i,hm i⟩,Finset.mem_univ _,rfl⟩)
    · rfl
  simp only [he]
  apply continuous_finset_sum
  intro y _
  by_cases h : Function.Injective y ∧ (∀ i, y i ∈ X)
  · simp only [F,if_pos h]
    exact (continuous_rotated hf).comp (continuous_id.prodMk continuous_const)
  · simp only [F,if_neg h]
    exact continuous_const

variable [MeasurableSpace Ω] [MeasurableSpace (Orientation d)] [BorelSpace (Orientation d)]

theorem oriented_test_measurable (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (hm : ∀ h : (k → d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      Measurable (fun z => observable h (X z)))
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Measurable (fun z => observable f (orientedSet X z)) := by
  simp only [oriented_observable]
  letI : TopologicalSpace.MetrizableSpace (Matrix d d ℝ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (d → d → ℝ))
  letI : SecondCountableTopology (Matrix d d ℝ) :=
    inferInstanceAs (SecondCountableTopology (d → d → ℝ))
  letI : TopologicalSpace.MetrizableSpace (Orientation d) :=
    (Topology.IsEmbedding.subtypeVal (p:=fun A : Matrix d d ℝ => A.transpose * A = 1)).metrizableSpace
  letI : SecondCountableTopology (Orientation d) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix d d ℝ) Subtype.val
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun Q z => observable (rotated f Q) (X z))
  · exact fun z => rotated_observable_continuous _ (hx z) hf hs
  · intro Q
    apply hm _ ((continuous_rotated hf).comp (continuous_const.prodMk continuous_id))
    obtain ⟨K,hK,hz⟩ := rotated_support hs
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hz Q x hn))
      hK.isClosed

#print axioms rotated_observable_continuous
#print axioms oriented_test_measurable

end Paper2.Period
