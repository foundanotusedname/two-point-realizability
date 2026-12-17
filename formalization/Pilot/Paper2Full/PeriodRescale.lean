import Pilot.Paper2Full.PeriodDiagonal
import Pilot.Paper2Full.PeriodNormalization

/-!
# Simultaneous selection and exact normalization

The single diagonal index controls every listed observable and the
intensity. The scale converges to one and gives exact prescribed density
on a tail of this same diagonal.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

theorem select_and_normalize {m : ℕ → ℕ} (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ)
    (hv : ∀ l, IsUnit (basis (V l)).det)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (h : Tendsto (fun l => average (fun y : Fin 1 → d → ℝ => φ (y 0)) id (V l))
      atTop (𝓝 ρ)) {Q : Type} (U : ℕ → ℕ → Q → ℝ) (b : ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (ht : ∀ i, TendstoUniformly (fun l q => U l i q) (fun _ => b i) atTop)
    (hr : ∀ l, Tendsto (R l) atTop (𝓝 ((m l : ℝ) / |(basis (V l)).det|)))
    (he : ∀ l i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ q r : Q,
      U l i q - ε ≤ F l j i ∧ F l j i ≤ U l i r + ε) :
    ∃ j : ℕ → ℕ, ∃ scale : ℕ → ℝ, (∀ l, l ≤ j l) ∧
      (∀ i, Tendsto (fun l => F l (j l) i) atTop (𝓝 (b i))) ∧
      Tendsto (fun l => R l (j l)) atTop (𝓝 ρ) ∧ Tendsto scale atTop (𝓝 1) ∧
      ∀ᶠ l in atTop, 0 < R l (j l) ∧ 0 < scale l ∧ R l (j l) / (scale l) ^ Fintype.card d = ρ := by
  obtain ⟨j,hj,hd,hf⟩ := component_diagonal U b F
    (fun l => (m l : ℝ) / |(basis (V l)).det|) R ht hr he
  refine ⟨j, fun l => dilution (Fintype.card d) ρ (R l (j l)), hj,hf,?_⟩
  exact selected_density V hv hc hs hu hρ h (b := fun l => R l (j l)) hd

#print axioms select_and_normalize

end Paper2.Period
