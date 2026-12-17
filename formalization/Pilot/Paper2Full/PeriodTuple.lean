import Pilot.Paper2Full.PeriodPhase

/-!
# Factorial statistics depend only on the visible points

For a simple configuration the tuple sum over labels equals a sum over
actual locations. Compactly supported tests consequently depend only on
membership of locations inside their observation window.
-/

open Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1500000

variable {d p k : Type} [Fintype d] [Fintype k]

def observable (f : (k → d → ℝ) → ℝ) (X : Set (d → ℝ)) : ℝ := by
  classical
  exact ∑' y : k → d → ℝ, if Function.Injective y ∧ (∀ i, y i ∈ X) then f y else 0

/-- Reindex the sum by all tuples of locations in the point set. -/
theorem factorial_observable (f : (k → d → ℝ) → ℝ) (V : Matrix d (d ⊕ p) ℝ)
    (u : d → ℝ) (hi : Function.Injective (point V u)) :
    factorial f V u = observable f (Set.range (point V u)) := by
  classical
  let L (b : k → p × (d → ℤ)) := point V u ∘ b
  have hL : Function.Injective L := fun x y h => funext fun i => hi (congrFun h i)
  let e := Equiv.ofInjective L hL
  let G (y : k → d → ℝ) := if Function.Injective y ∧ (∀ i, y i ∈ Set.range (point V u))
    then f y else 0
  have hs : Function.support G ⊆ Set.range L := by
    intro y hy
    have hm : ∀ i, y i ∈ Set.range (point V u) := by
      by_contra hn
      exact hy (if_neg (fun h => hn h.2))
    choose b hb using hm
    exact ⟨b, funext hb⟩
  change factorial f V u = ∑' y, G y
  rw [← tsum_subtype_eq_of_support_subset hs, ← e.tsum_eq]
  unfold factorial
  apply tsum_congr
  intro b
  change _ = G (point V u ∘ b)
  have hinj : Function.Injective (point V u ∘ b) ↔ Function.Injective b :=
    ⟨fun hh _ _ h => hh (congrArg (point V u) h), fun hh => hi.comp hh⟩
  have hr : ∀ i, (point V u ∘ b) i ∈ Set.range (point V u) := fun i => ⟨b i, rfl⟩
  simp only [G, hinj, hr, implies_true, and_true]

/-- The observation at any finite order depends only on the point set
inside the window containing every coordinate of any contributing tuple. -/
theorem observable_congr {f : (k → d → ℝ) → ℝ} {X Y S : Set (d → ℝ)}
    (hs : ∀ y, f y ≠ 0 → ∀ i, y i ∈ S)
    (he : ∀ x ∈ S, x ∈ X ↔ x ∈ Y) : observable f X = observable f Y := by
  classical
  unfold observable
  apply tsum_congr
  intro y
  by_cases h : f y = 0
  · simp [h]
  have hh : (∀ i, y i ∈ X) ↔ (∀ i, y i ∈ Y) := forall_congr' fun i => he _ (hs y h i)
  simp only [hh]

#print axioms observable
#print axioms factorial_observable
#print axioms observable_congr

end Paper2.Period
