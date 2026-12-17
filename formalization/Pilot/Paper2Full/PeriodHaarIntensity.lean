import Pilot.Paper2Full.PeriodHaarBound
import Pilot.Paper2Full.PeriodUniversal

/-!
# Intensity of the Haar-averaged process

The determinant of every orthogonal matrix has modulus one. Hence each
orientation gives the same first moment measure, including when the
original law is not isotropic. The product integral is justified by the
second moment estimate on the common observation window.
-/

open Set Matrix MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2500000
variable {d Ω : Type} [Fintype d] [DecidableEq d]

theorem orientation_preserves_volume (Q : Orientation d) :
    MeasurePreserving (fun y => Q.val *ᵥ y) volume volume := by
  have hd : Q.val.det * Q.val.det = 1 := by
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using
      congrArg Matrix.det Q.property
  have hdet : |Q.val.det| = 1 := by
    rcases le_total 0 Q.val.det with h | h
    · rw [abs_of_nonneg h]
      nlinarith
    · rw [abs_of_nonpos h]
      nlinarith
  have hn : Q.val.det ≠ 0 := by
    intro h
    simp [h] at hdet
  refine ⟨Q.val.toLin'.continuous_of_finiteDimensional.measurable,?_⟩
  change Measure.map Q.val.toLin' volume = volume
  simpa only [abs_inv,hdet,inv_one,ENNReal.ofReal_one,one_smul] using
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn

theorem oriented_support (Q : Orientation d) {f : (d → ℝ) → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (fun y => f (Q.val *ᵥ y)) := by
  have hc : Continuous (fun y => Q.valᵀ *ᵥ y) := continuous_const.matrix_mulVec continuous_id
  apply (hs.image hc).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hs.image hc).isClosed
  intro x hx
  refine ⟨Q.val *ᵥ x,subset_tsupport f hx,?_⟩
  change Q.valᵀ *ᵥ (Q.val *ᵥ x) = x
  rw [mulVec_mulVec,Q.property,one_mulVec]

variable [MeasurableSpace Ω] [MeasurableSpace (Orientation d)] [BorelSpace (Orientation d)]
  {ν : Measure (Orientation d)} {μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem oriented_count_measurable (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (h1 : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z))) (r : ℝ) :
    Measurable (massAt (orientedSet X) (orientedSet_finite X hx) r) := by
  apply count_from_tests
  intro f hf hs
  exact oriented_test_measurable X hx h1 (hf.comp (continuous_apply 0)) (one_support hs)

theorem oriented_intensity (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (hi : ∀ r, 0 < r → Integrable (fun z => massAt X hx r z ^ 2) μ)
    (h1 : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    {ρ : ℝ} (hρ : ∀ h : (d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      (∫ z, observable (fun y : Fin 1 → d → ℝ => h (y 0)) (X z) ∂μ) = ρ * ∫ y, h y ∂volume)
    {f : (d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ z, observable (fun y : Fin 1 → d → ℝ => f (y 0)) (orientedSet X z) ∂ν.prod μ) =
      ρ * ∫ y, f y ∂volume := by
  let F (y : Fin 1 → d → ℝ) := f (y 0)
  have hc : Continuous F := hf.comp (continuous_apply 0)
  have ho := oriented_test_measurable X hx h1 hc (one_support hs)
  have hsq (r : ℝ) (_ : 0 < r) := oriented_count_second (ν := ν) X hx hi r
    (oriented_count_measurable X hx h1 r)
  have hI := test_integrable (by decide : 1 ≤ 2) (orientedSet X) (orientedSet_finite X hx)
    hsq F hc (one_support hs) ho
  have he (Q : Orientation d) :
      (∫ x, observable F (orientedSet X (Q,x)) ∂μ) = ρ * ∫ y, f y ∂volume := by
    simp only [oriented_observable]
    have hF : Continuous (fun y => f (Q.val *ᵥ y)) :=
      hf.comp (continuous_const.matrix_mulVec continuous_id)
    change (∫ x, observable (fun y : Fin 1 → d → ℝ => f (Q.val *ᵥ y 0)) (X x) ∂μ) = _
    rw [hρ _ hF (oriented_support Q hs)]
    have hp := orientation_preserves_volume Q
    rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,hp.map_eq]
  change (∫ z, observable F (orientedSet X z) ∂ν.prod μ) = _
  rw [integral_prod _ hI]
  simp [he,Measure.real]

#print axioms orientation_preserves_volume
#print axioms oriented_support
#print axioms oriented_count_measurable
#print axioms oriented_intensity

end Paper2.Period
