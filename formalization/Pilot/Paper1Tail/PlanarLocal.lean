import Pilot.Paper1Tail.PlanarGreedy
import Mathlib.Topology.MetricSpace.Basic

/-! A failed search at depth n fixes membership among all completions
of the labels and the old set in the closed ball of radius n times s. -/
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} [PseudoMetricSpace I] (E : I → I → Prop) (A A' : I → Prop) (r r' : I → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hE : ∀ x y, E x y → dist x y ≤ s)
include hs hE

theorem trial_local (n : ℕ) (x : I)
    (he : ∀ y, dist x y ≤ n*s → (A y ↔ A' y) ∧ r y = r' y) :
    (trial E A r n x ↔ trial E A' r' n x) ∧ (descends E A r n x ↔ descends E A' r' n x) := by
  induction n generalizing x with
  | zero => simp only [trial,descends,iff_self,true_and]; exact (he x (by simp)).1
  | succ n ih =>
    have h₀ := he x (by rw [dist_self]; positivity)
    have h₁ (y : I) (hy : E x y) := he y (by push_cast; nlinarith [hE x y hy])
    have h₂ (y : I) (hy : E x y) := ih y (fun z hz =>
      he z (by push_cast; linarith [hE x y hy,dist_triangle x y z]))
    have hh (y : I) (hy : E x y) : earlier E A r x y ↔ earlier E A' r' x y := by
      rw [earlier,earlier,(h₁ y hy).1,(h₁ y hy).2,h₀.2]
    simp only [trial,descends,h₀.1]
    constructor
    · apply and_congr_right
      intro _
      apply forall_congr'
      intro y
      by_cases hy : E x y
      · rw [hh y hy,(h₂ y hy).1]
      · simp [earlier,hy]
    · apply and_congr_right
      intro _
      apply exists_congr
      intro y
      by_cases hy : E x y
      · rw [hh y hy,(h₂ y hy).2]
      · simp [earlier,hy]

theorem chosen_local (n : ℕ) (x : I) (h : ¬descends E A r n x)
    (he : ∀ y, dist x y ≤ n*s → (A y ↔ A' y) ∧ r y = r' y) :
    chosen E A r x ↔ chosen E A' r' x := by
  obtain ⟨h₁,h₂⟩ := trial_local E A A' r r' hs hE n x he
  exact (chosen_iff E A r h).trans (h₁.trans (chosen_iff E A' r' (mt h₂.mpr h)).symm)

omit hs hE [PseudoMetricSpace I] in
theorem chosen_equiv (e : I ≃ I) (hE : ∀ x y, E x y ↔ E (e x) (e y))
    (hA : ∀ x, A x ↔ A' (e x)) (hr : ∀ x, r x = r' (e x)) (x : I) :
    chosen E A r x ↔ chosen E A' r' (e x) := by
  have hh (x y) : earlier E A r x y ↔ earlier E A' r' (e x) (e y) := by
    rw [earlier,earlier,hE,hA,hr,hr]
  have h (n : ℕ) (x : I) :
      (trial E A r n x ↔ trial E A' r' n (e x)) ∧ (descends E A r n x ↔ descends E A' r' n (e x)) := by
    induction n generalizing x with
    | zero => exact ⟨Iff.rfl,hA x⟩
    | succ n ih =>
      simp only [trial,descends,hA x]
      constructor
      · apply and_congr_right
        intro _
        constructor
        · intro h y
          obtain ⟨z,rfl⟩ := e.surjective y
          exact (imp_congr (hh x z) (not_congr (ih z).1)).mp (h z)
        · exact fun h y => (imp_congr (hh x y) (not_congr (ih y).1)).mpr (h (e y))
      · apply and_congr_right
        intro _
        constructor
        · rintro ⟨y,hy⟩
          exact ⟨e y,(and_congr (hh x y) (ih y).2).mp hy⟩
        · rintro ⟨y,hy⟩
          obtain ⟨z,rfl⟩ := e.surjective y
          exact ⟨z,(and_congr (hh x z) (ih z).2).mpr hy⟩
  exact exists_congr fun n => and_congr (not_congr (h n x).2) (h n x).1

#print axioms trial_local
#print axioms chosen_local
#print axioms chosen_equiv
end Paper1Tail.Planar
end
