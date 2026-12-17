import Pilot.Paper2Full.PeriodLawFamily
import Pilot.Paper2Full.PeriodMoments

/-!
# Countable tests for factorial moments and Laplace functionals of selected laws

The index of the sequence need not identify a common sample space. All
bounds are integrals under the law at the corresponding index.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3000000
variable {d k Ω : Type} [Fintype d] [Fintype k] [MeasurableSpace Ω]
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)] {μ : Measure Ω}

theorem law_moment_family (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x => observable f (X x)) μ) :
    ∃ F : MomentList → (k → d → ℝ) → ℝ,
      (∀ i, Continuous (F i) ∧ HasCompactSupport (F i)) ∧
      ∀ (Y : ∀ l, Ξ l → Set (d → ℝ)) (ν : ∀ l, Measure (Ξ l)),
        (∀ l z, ∀ C : Set (d → ℝ), IsCompact C → (Y l z ∩ C).Finite) →
        (∀ l, ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Integrable (fun z => observable f (Y l z)) (ν l)) →
        (∀ i, Tendsto (fun l => ∫ z, observable (F i) (Y l z) ∂ν l) atTop
          (𝓝 (∫ x, observable (F i) (X x) ∂μ))) →
        ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Tendsto (fun l => ∫ z, observable f (Y l z) ∂ν l) atTop
            (𝓝 (∫ x, observable f (X x) ∂μ)) := by
  obtain ⟨F,H,hF,hH,ht⟩ := law_test_family (Ξ := Ξ) (μ := μ) (k := k) X hx
    (fun _ => True) trivial id (fun _ _ => le_rfl)
    (fun f hc hs _ => hi f hc hs) (fun f hc hs _ => hi f hc hs)
  refine ⟨Sum.elim H (fun z => F z.1 z.2),?_,?_⟩
  · rintro (n | ⟨n,j⟩)
    · exact ⟨(hH n).1,(hH n).2.1⟩
    · exact ⟨(hF n j).1,(hF n j).2.1⟩
  · intro Y ν hy hiy hu f hc hs
    exact ht Y ν hy (fun l g cg sg _ => hiy l g cg sg) (fun l g cg sg _ => hiy l g cg sg)
      (fun n j => hu (.inr (n,j))) (fun n => hu (.inl n)) f hc hs trivial

theorem clipped_integrable [IsProbabilityMeasure μ] {f : Ω → ℝ} (hi : Integrable f μ) :
    Integrable (fun z => Real.exp (-(max (f z) 0))) μ := by
  have hc : Continuous (fun a : ℝ => Real.exp (-(max a 0))) := by fun_prop
  apply (integrable_const (1 : ℝ)).mono' (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))

theorem law_laplace_family [IsProbabilityMeasure μ] (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x => observable f (X x)) μ) :
    ∃ F : ℕ × ℕ → (k → d → ℝ) → ℝ,
      (∀ i, Continuous (F i) ∧ HasCompactSupport (F i) ∧ ∀ y, 0 ≤ F i y) ∧
      ∀ (Y : ∀ l, Ξ l → Set (d → ℝ)) (ν : ∀ l, Measure (Ξ l)),
        (∀ l, IsProbabilityMeasure (ν l)) →
        (∀ l z, ∀ C : Set (d → ℝ), IsCompact C → (Y l z ∩ C).Finite) →
        (∀ l, ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Integrable (fun z => observable f (Y l z)) (ν l)) →
        (∀ i, Tendsto (fun l => ∫ z, Real.exp (-observable (F i) (Y l z)) ∂ν l) atTop
          (𝓝 (∫ x, Real.exp (-observable (F i) (X x)) ∂μ))) →
        (∀ h : (k → d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
          Tendsto (fun l => ∫ z, observable h (Y l z) ∂ν l) atTop
            (𝓝 (∫ x, observable h (X x) ∂μ))) →
        ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
          Tendsto (fun l => ∫ z, Real.exp (-observable f (Y l z)) ∂ν l) atTop
            (𝓝 (∫ x, Real.exp (-observable f (X x)) ∂μ)) := by
  let G := fun a : ℝ => Real.exp (-(max a 0))
  obtain ⟨F,H,hF,hH,ht⟩ := law_test_family (Ξ := Ξ) (μ := μ) (k := k) X hx
    (fun f => ∀ y, 0 ≤ f y) (fun _ => le_rfl) G laplace_contraction
    (fun f h s _ => clipped_integrable (hi f h s)) (fun f h s _ => hi f h s)
  have he (g : (k → d → ℝ) → ℝ) (hg : ∀ y, 0 ≤ g y) (A : Set (d → ℝ)) :
      G (observable g A) = Real.exp (-observable g A) := by
    unfold G
    rw [max_eq_left (observable_nonnegative hg _)]
  refine ⟨fun i => F i.1 i.2,fun i => hF i.1 i.2,?_⟩
  intro Y ν hp hy hiy hu hlim f hf hs hn
  have hcl (n j : ℕ) : Tendsto (fun l => ∫ z, G (observable (F n j) (Y l z)) ∂ν l) atTop
      (𝓝 (∫ x, G (observable (F n j) (X x)) ∂μ)) := by
    simp only [he _ (hF n j).2.2]
    exact hu (n,j)
  have hres := ht Y ν hy (fun l g h s _ => @clipped_integrable _ _ (ν l) (hp l) _ (hiy l g h s))
    (fun l g h s _ => hiy l g h s) hcl (fun n => hlim _ (hH n).1 (hH n).2.1) f hf hs hn
  simpa only [he f hn] using hres

#print axioms law_moment_family
#print axioms clipped_integrable
#print axioms law_laplace_family

end Paper2.Period
