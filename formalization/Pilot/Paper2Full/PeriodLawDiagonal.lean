import Pilot.Paper2Full.PeriodJointDiagonal
import Pilot.Paper2Full.PeriodLawMoments

/-!
# Diagonal component selection for point process tests

The estimates for a fixed period only involve intervals of orientation
averages. Their convergence in the period index supplies one sequence
of component laws with convergence on every compactly supported test.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 4400000
variable {d Ω Q : Type} [Fintype d] [MeasurableSpace Ω]
  {Ξ : ℕ → Type} [∀ l, MeasurableSpace (Ξ l)] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem law_diagonal (X : Ω → Set (d → ℝ))
    (Y : ∀ l, ℕ → Ξ l → Set (d → ℝ)) (ν : ∀ l, ℕ → Measure (Ξ l))
    (hp : ∀ l j, IsProbabilityMeasure (ν l j))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (hy : ∀ l j z, ∀ C : Set (d → ℝ), IsCompact C → (Y l j z ∩ C).Finite)
    (hi1 : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x => observable f (X x)) μ)
    (hy1 : ∀ l j, ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y l j z)) (ν l j))
    (hi2 : ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x => observable f (X x)) μ)
    (hy2 : ∀ l j, ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y l j z)) (ν l j))
    (D : ℕ → ℝ) (R : ℕ → ℕ → ℝ) {ρ : ℝ} (hd : Tendsto D atTop (𝓝 ρ))
    (hr : ∀ l, Tendsto (R l) atTop (𝓝 (D l)))
    (U : ℕ → ((Fin 1 → d → ℝ) → ℝ) → Q → ℝ)
    (ha : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      TendstoUniformly (fun l q => U l f q) (fun _ => ∫ x, observable f (X x) ∂μ) atTop)
    (hea : ∀ l, ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      nearRange (U l f) (fun j => ∫ z, observable f (Y l j z) ∂ν l j))
    (V : ℕ → ((Fin 2 → d → ℝ) → ℝ) → Q → ℝ)
    (hb : ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      TendstoUniformly (fun l q => V l f q) (fun _ => ∫ x, observable f (X x) ∂μ) atTop)
    (heb : ∀ l, ∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      nearRange (V l f) (fun j => ∫ z, observable f (Y l j z) ∂ν l j))
    (W : ℕ → ((Fin 1 → d → ℝ) → ℝ) → Q → ℝ)
    (hc : ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      TendstoUniformly (fun l q => W l f q) (fun _ => ∫ x, Real.exp (-observable f (X x)) ∂μ) atTop)
    (hec : ∀ l, ∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      nearRange (W l f) (fun j => ∫ z, Real.exp (-observable f (Y l j z)) ∂ν l j)) :
    ∃ j : ℕ → ℕ, (∀ l, l ≤ j l) ∧ Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧
      (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun l => ∫ z, observable f (Y l (j l) z) ∂ν l (j l)) atTop
          (𝓝 (∫ x, observable f (X x) ∂μ))) ∧
      (∀ f : (Fin 2 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun l => ∫ z, observable f (Y l (j l) z) ∂ν l (j l)) atTop
          (𝓝 (∫ x, observable f (X x) ∂μ))) ∧
      (∀ f : (Fin 1 → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
        Tendsto (fun l => ∫ z, Real.exp (-observable f (Y l (j l) z)) ∂ν l (j l)) atTop
          (𝓝 (∫ x, Real.exp (-observable f (X x)) ∂μ))) := by
  obtain ⟨A,hA,tA⟩ := law_moment_family (Ξ := Ξ) X hx hi1
  obtain ⟨B,hB,tB⟩ := law_moment_family (Ξ := Ξ) X hx hi2
  obtain ⟨C,hC,tC⟩ := law_laplace_family (Ξ := Ξ) X hx hi1
  obtain ⟨j,hj,hR,u,v,w⟩ := joint_diagonal (Q := Q) (I := MomentList) (J := MomentList)
    (K := ℕ × ℕ) (.inl 0) D R hd hr
    (fun l i => U l (A i)) (fun i => ∫ x, observable (A i) (X x) ∂μ)
    (fun l j i => ∫ z, observable (A i) (Y l j z) ∂ν l j)
    (fun l i => V l (B i)) (fun i => ∫ x, observable (B i) (X x) ∂μ)
    (fun l j i => ∫ z, observable (B i) (Y l j z) ∂ν l j)
    (fun l i => W l (C i)) (fun i => ∫ x, Real.exp (-observable (C i) (X x)) ∂μ)
    (fun l j i => ∫ z, Real.exp (-observable (C i) (Y l j z)) ∂ν l j)
    (fun i => ha _ (hA i).1 (hA i).2)
    (fun i => hb _ (hB i).1 (hB i).2)
    (fun i => hc _ (hC i).1 (hC i).2.1 (hC i).2.2)
    (fun l i => hea l _ (hA i).1 (hA i).2)
    (fun l i => heb l _ (hB i).1 (hB i).2)
    (fun l i => hec l _ (hC i).1 (hC i).2.1 (hC i).2.2)
  let Z := fun l => Y l (j l)
  let P := fun l => ν l (j l)
  have hZ := fun l => hy l (j l)
  have h1 := fun l => hy1 l (j l)
  have hm := tA Z P hZ h1 u
  exact ⟨j,hj,hR,hm,tB Z P hZ (fun l => hy2 l (j l)) v,
    tC Z P (fun l => hp l (j l)) hZ h1 w hm⟩

#print axioms law_diagonal

end Paper2.Period
