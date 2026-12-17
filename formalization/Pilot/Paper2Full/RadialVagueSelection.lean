import Pilot.Paper2Full.RadialDeterminingTests
import Pilot.Paper2Full.RadialExpectationCompact

/-! Ergodic selection directly on laws of random locally finite measures.
A distinguished nonnegative observable may be unbounded provided its
expectation converges on the same subsequence as the bounded tests. -/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Period
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3000000
variable {d : ℕ}

theorem ergodic_vague_selector (C : Set (Measure (Measure (Space d))))
    (hp : ∀ P ∈ C, IsProbabilityMeasure P)
    (hl : ∀ P ∈ C, ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ) (hne : C.Nonempty)
    (hc : ∀ P ∈ C, ∀ A : Set (Measure (Space d)), MeasurableSet A → P A ≠ 0 →
      (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' A =ᵐ[P] A) →
      eventLaw P A ∈ C)
    (G : Measure (Space d) → ℝ≥0∞) (hg : ∀ P ∈ C, (∫⁻ ξ, G ξ ∂P) ≠ ∞)
    (hs : ∀ P : ℕ → Measure (Measure (Space d)), (∀ n, P n ∈ C) →
      ∃ Q ∈ C, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => (∫⁻ ξ, G ξ ∂P (ψ n)).toReal) atTop (𝓝 (∫⁻ ξ, G ξ ∂Q).toReal) ∧
        ∀ F : Measure (Space d) → ℝ, Measurable F →
          Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
          Tendsto (fun n => ∫ ξ, F ξ ∂P (ψ n)) atTop (𝓝 (∫ ξ, F ξ ∂Q))) :
    ∃ P ∈ C, (∀ Q ∈ C, (∫⁻ ξ, G ξ ∂Q) ≤ ∫⁻ ξ, G ξ ∂P) ∧
      ∀ A : Set (Measure (Space d)), MeasurableSet A →
        (∀ w : Space d, (fun ξ : Measure (Space d) => ξ.map (fun y => w+y)) ⁻¹' A =ᵐ[P] A) →
        P A = 0 ∨ P Aᶜ = 0 := by
  obtain ⟨F,hF,hi⟩ := determining_vague_tests d
  let T := fun (w : Space d) (ξ : Measure (Space d)) => ξ.map (fun y => w+y)
  have hf (P) (hP : P ∈ C) (j) : (∫⁻ ξ, F j ξ ∂P) ≠ ∞ := by
    haveI := hp P hP
    rw [← bounded_toReal_integral P (hF j).1 ENNReal.one_ne_top (hF j).2.2]
    exact ENNReal.ofReal_ne_top
  apply select_ergodic_law T C hp hne hc G F hg hf
  · exact fun P hP Q hQ => hi P Q (hp P hP) (hp Q hQ) (hl P hP) (hl Q hQ)
  intro P hP
  obtain ⟨Q,hQ,ψ,hψ,ht,hw⟩ := hs P hP
  haveI := hp Q hQ
  haveI : ∀ n, IsProbabilityMeasure (P (ψ n)) := fun n => hp _ (hP _)
  refine ⟨Q,hQ,ψ,hψ,ht,?_⟩
  intro j
  exact (ENNReal.tendsto_toReal (hf Q hQ j)).comp (bounded_lintegral_limit
    (fun n => P (ψ n)) Q hw (hF j).1 (hF j).2.1 ENNReal.one_ne_top (hF j).2.2)

#print axioms ergodic_vague_selector
end Paper2.Selection
end
