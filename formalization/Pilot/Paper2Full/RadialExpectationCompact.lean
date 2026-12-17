import Pilot.Paper2Full.RadialExtremeSelection
import Mathlib.Topology.Sequences

/-! Sequential compactness of a family for a countable collection of
observables implies compactness of the vector of expectations. The
maximization is done jointly with the determining coordinates. -/
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 800000
variable {Ω I J : Type} [MeasurableSpace Ω] [Countable J]

theorem expectation_compact (C : Set (Measure Ω)) (F : J → Ω → ℝ≥0∞)
    (hs : ∀ P : ℕ → Measure Ω, (∀ n, P n ∈ C) →
      ∃ Q ∈ C, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j,
        Tendsto (fun n => (∫⁻ x, F j x ∂P (ψ n)).toReal) atTop (𝓝 (∫⁻ x, F j x ∂Q).toReal)) :
    IsCompact ((fun P : Measure Ω => fun j => (∫⁻ x, F j x ∂P).toReal) '' C) := by
  apply IsSeqCompact.isCompact
  intro x hx
  choose P hP he using hx
  obtain ⟨Q,hQ,ψ,hψ,hw⟩ := hs P hP
  refine ⟨_,mem_image_of_mem _ hQ,ψ,hψ,tendsto_pi_nhds.mpr ?_⟩
  intro j
  change Tendsto (fun n => x (ψ n) j) atTop (𝓝 (∫⁻ ω, F j ω ∂Q).toReal)
  exact (hw j).congr (fun n => congrFun (he (ψ n)) j)

theorem select_ergodic_law (T : I → Ω → Ω) (C : Set (Measure Ω))
    (hp : ∀ P ∈ C, IsProbabilityMeasure P) (hne : C.Nonempty)
    (hc : ∀ P ∈ C, ∀ A : Set Ω, MeasurableSet A → P A ≠ 0 →
      (∀ w, T w ⁻¹' A =ᵐ[P] A) → eventLaw P A ∈ C)
    (G : Ω → ℝ≥0∞) (F : J → Ω → ℝ≥0∞)
    (hg : ∀ P ∈ C, (∫⁻ ω, G ω ∂P) ≠ ∞)
    (hf : ∀ P ∈ C, ∀ j, (∫⁻ ω, F j ω ∂P) ≠ ∞)
    (hinj : ∀ P ∈ C, ∀ Q ∈ C, (∀ j, (∫⁻ x, F j x ∂P) = ∫⁻ x, F j x ∂Q) → P = Q)
    (hs : ∀ P : ℕ → Measure Ω, (∀ n, P n ∈ C) →
      ∃ Q ∈ C, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun n => (∫⁻ x, G x ∂P (ψ n)).toReal) atTop (𝓝 (∫⁻ x, G x ∂Q).toReal) ∧
        ∀ j, Tendsto (fun n => (∫⁻ x, F j x ∂P (ψ n)).toReal) atTop (𝓝 (∫⁻ x, F j x ∂Q).toReal)) :
    ∃ P ∈ C, (∀ Q ∈ C, (∫⁻ x, G x ∂Q) ≤ ∫⁻ x, G x ∂P) ∧
      ∀ A : Set Ω, MeasurableSet A → (∀ w, T w ⁻¹' A =ᵐ[P] A) → P A = 0 ∨ P Aᶜ = 0 := by
  let H : Option J → Ω → ℝ≥0∞ := fun k => k.elim G F
  have ht : ∀ P ∈ C, ∀ j, (∫⁻ ω, H j ω ∂P) ≠ ∞ := by
    intro P hP k
    cases k with
    | none => exact hg P hP
    | some j => exact hf P hP j
  have hi : InjOn (fun P : Measure Ω => fun k => (∫⁻ ω, H k ω ∂P).toReal) C := by
    intro P hP Q hQ he
    apply hinj P hP Q hQ
    intro j
    exact (ENNReal.toReal_eq_toReal_iff' (hf P hP j) (hf Q hQ j)).mp (congrFun he (some j))
  have hco : IsCompact ((fun P : Measure Ω => fun k => (∫⁻ ω, H k ω ∂P).toReal) '' C) := by
    apply expectation_compact
    intro P hP
    obtain ⟨Q,hQ,ψ,hψ,hw,hf'⟩ := hs P hP
    refine ⟨Q,hQ,ψ,hψ,?_⟩
    intro k
    cases k with
    | none => exact hw
    | some j => exact hf' j
  obtain ⟨P,hP,hmax,he⟩ := ergodic_max_expectation T C hp hne hc H ht none hi hco
  exact ⟨P,hP,fun Q hQ => (ENNReal.toReal_le_toReal (hg Q hQ) (hg P hP)).mp (hmax Q hQ),he⟩

#print axioms expectation_compact
#print axioms select_ergodic_law
end Paper2.Selection
end
