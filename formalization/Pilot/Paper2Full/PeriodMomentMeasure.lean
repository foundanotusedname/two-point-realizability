import Pilot.Paper2Full.PeriodMoments
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The locally finite factorial moment measure

The positive functional integrates the ordered distinct-tuple sum on the
actual locally finite sample. Its representing measure is evaluated on
all continuous compactly supported kernels on the full product space.
-/

open Set MeasureTheory Filter Topology CompactlySupported CompactlySupportedContinuousMap
open scoped Classical
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2600000
variable {d k Ω : Type} [Fintype d] [Fintype k] [MeasurableSpace Ω]
  {μ : Measure Ω}

theorem observable_summable (X : Set (d → ℝ))
    (hx : ∀ K : Set (d → ℝ), IsCompact K → (X ∩ K).Finite)
    {f : (k → d → ℝ) → ℝ} (hs : HasCompactSupport f) :
    Summable (fun y : k → d → ℝ => if Function.Injective y ∧ (∀ i, y i ∈ X) then f y else 0) := by
  classical
  let K := ⋃ i : k, (fun y : k → d → ℝ => y i) '' tsupport f
  have hK : IsCompact K := isCompact_iUnion fun i => hs.image (continuous_apply i)
  let W := (hx K hK).toFinset
  let B := Finset.univ.image (fun y : k → ↥W => fun i => (y i).val)
  apply summable_of_ne_finset_zero (s := B)
  intro y hy
  split_ifs with h
  · by_contra hne
    have ht := subset_tsupport f hne
    have hm (i : k) : y i ∈ W := (hx K hK).mem_toFinset.mpr
      ⟨h.2 i,mem_iUnion.mpr ⟨i,_,ht,rfl⟩⟩
    exact hy (Finset.mem_image.mpr ⟨fun i => ⟨y i,hm i⟩,Finset.mem_univ _,rfl⟩)
  · rfl

theorem observable_add (X : Set (d → ℝ))
    (hx : ∀ K : Set (d → ℝ), IsCompact K → (X ∩ K).Finite)
    (f g : C_c((k → d → ℝ), ℝ)) :
    observable (⇑(f + g)) X = observable (⇑f) X + observable (⇑g) X := by
  classical
  unfold observable
  rw [← (observable_summable X hx f.hasCompactSupport).tsum_add
    (observable_summable X hx g.hasCompactSupport)]
  apply tsum_congr
  intro y
  split_ifs <;> simp

theorem observable_smul (X : Set (d → ℝ)) (a : ℝ) (f : C_c((k → d → ℝ), ℝ)) :
    observable (⇑(a • f)) X = a * observable (⇑f) X := by
  classical
  unfold observable
  rw [← tsum_mul_left]
  apply tsum_congr
  intro y
  split_ifs <;> simp

theorem factorial_measure_exists (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ K : Set (d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (X z)) μ) :
    ∃ α : Measure (k → d → ℝ), IsLocallyFiniteMeasure α ∧
      ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        (∫ y, f y ∂α) = ∫ z, observable f (X z) ∂μ := by
  let L : C_c((k → d → ℝ), ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ z, observable (⇑f) (X z) ∂μ
    map_add' := by
      intro f g
      have he (z : Ω) := observable_add (X z) (hx z) f g
      simp only [he]
      exact integral_add (hi _ f.continuous f.hasCompactSupport)
        (hi _ g.continuous g.hasCompactSupport)
    map_smul' := by
      intro a f
      simp only [observable_smul,integral_const_mul,RingHom.id_apply,smul_eq_mul] }
  have hpos : ∀ f, 0 ≤ f → 0 ≤ L f := by
    intro f hf
    exact integral_nonneg fun z => observable_nonnegative (fun y => hf y) (X z)
  refine ⟨RealRMK.rieszMeasure hpos,?_,?_⟩
  · unfold RealRMK.rieszMeasure
    infer_instance
  · intro f hf hs
    let g : C_c((k → d → ℝ), ℝ) := ⟨⟨f,hf⟩,hs⟩
    exact RealRMK.integral_rieszMeasure hpos g

#print axioms observable_summable
#print axioms observable_add
#print axioms observable_smul
#print axioms factorial_measure_exists

end Paper2.Period
