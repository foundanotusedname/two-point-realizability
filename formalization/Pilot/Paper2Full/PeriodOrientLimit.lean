import Pilot.Paper2Full.PeriodHaarIntensity
import Pilot.Paper2Full.PeriodUnitTest
import Pilot.Paper2Full.PeriodNormalization

/-!
# One deterministic template sequence for the Haar average of a stationary sample

No invariance under rotations is imposed on the starting law. Rotations
act on the first coordinate of the product probability space.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 4100000
variable {d Ω : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [MeasurableSpace Ω] [MeasurableSpace (Orientation d)] [BorelSpace (Orientation d)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem approximate_haar (X : Ω → Set (d → ℝ))
    (hx : ∀ z, ∀ C : Set (d → ℝ), IsCompact C → (X z ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hi : ∀ r, 0 < r → Integrable (fun z => massAt X hx r z ^ 2) μ)
    (h1 : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    (h2 : ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Measurable (fun z => observable f (X z)))
    {ρ : ℝ} (hρ : 0 < ρ) (hmean : ∀ h : (d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      (∫ z, observable (fun y : Fin 1 → d → ℝ => h (y 0)) (X z) ∂μ) = ρ * ∫ y, h y ∂volume) :
    ∃ (ν : Measure (Orientation d)) (m : ℕ → ℕ) (W : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
      IsProbabilityMeasure ν ∧ (∀ Q, MeasurePreserving (orientProduct Q) ν ν) ∧
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      Tendsto (fun l => (m l : ℝ) / |(basis (W l)).det|) atTop (𝓝 ρ) ∧
      (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        TendstoUniformly (fun l Q => average (rotated f Q) id (W l))
          (fun _ => ∫ z, observable f (orientedSet X z) ∂ν.prod μ) atTop) ∧
      (∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        TendstoUniformly (fun l Q => average (rotated f Q) id (W l))
          (fun _ => ∫ z, observable f (orientedSet X z) ∂ν.prod μ) atTop) ∧
      (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
        TendstoUniformly (fun l Q => average (rotated f Q) (fun a => Real.exp (-a)) (W l))
          (fun _ => ∫ z, Real.exp (-observable f (orientedSet X z)) ∂ν.prod μ) atTop) := by
  obtain ⟨ν,hν,hleft⟩ := exists_haar_orientation d
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨φ,hc,hs,_,hu⟩ := exists_unit_test d
  have hφ := oriented_intensity (ν := ν) X hx hi h1 hmean hc hs
  rw [hu,mul_one] at hφ
  have hsq (r : ℝ) (_ : 0 < r) := oriented_count_second (ν := ν) X hx hi r
    (oriented_count_measurable X hx h1 r)
  have hM1 := fun f h s => oriented_test_measurable X hx h1 (f := f) h s
  have hM2 := fun f h s => oriented_test_measurable X hx h2 (f := f) h s
  obtain ⟨m,W,hw,t1,t2,tl⟩ := universal_templates (μ := ν.prod μ) (orientedSet X)
    (orientedSet_finite X hx) (orientedShift T) (orientedShift_preserves hmeas hp)
    (orientedShift_measurable hmeas) (oriented_shift_action X T ht)
    (fun r _ => oriented_count_measurable X hx h1 r) hsq hM1 hM2 hc hs hu (hρ.trans_eq hφ.symm)
  have hv := fun l => (hw l).2.2
  have hinv := oriented_invariant (μ := μ) X hleft
  refine ⟨ν,m,W,hν,hleft,hw,?_,?_,?_,?_⟩
  · apply template_density_limit W hv hc hs hu
    rw [← hφ]
    exact t1 _ (hc.comp (continuous_apply 0)) (one_support hs)
  · intro f h s
    exact rotations_from_target W hv _ hinv t1 id (fun g hg sg _ => t1 g hg sg)
      h s (Or.inl rfl) (hM1 _ h s)
  · intro f h s
    exact rotations_from_target W hv _ hinv t2 id (fun g hg sg _ => t2 g hg sg)
      h s (Or.inl rfl) (hM2 _ h s)
  · intro f h s hn
    apply rotations_from_target W hv _ hinv t1 (fun a => Real.exp (-a)) _ h s
      (Or.inr ⟨hn,rfl⟩) (hM1 _ h s).neg.exp
    intro g hg sg hpos
    rcases hpos with he | ⟨hp',_⟩
    · have he0 : Real.exp (-(0 : ℝ)) = 0 := congrFun he 0
      simp at he0
    · exact tl _ hg sg hp'

#print axioms approximate_haar

end Paper2.Period
