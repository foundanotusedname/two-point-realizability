import Pilot.Paper2Full.WindowWeight

/-! A canonical tuple of positive weight contains no forbidden internal pair.
The condition is on particle indices, independently of the ordering. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
variable {E : Type} {n : ℕ} {u : E → ℝ≥0∞} {p q : E → E → ℝ≥0∞}

theorem pair_allowed {x : Fin n → E} (h : weight u (interaction p q) x ≠ 0)
    (i j : Fin n) (hij : i < j) : p (x i) (x j) ≠ ∞ := by
  intro he
  have hu : (∏ k, if i < k then interaction p q (x i) (x k) else 1) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hij,interaction,factor,he]
  apply h
  have hz : pairs (interaction p q) x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hu
  rw [weight,hz,mul_zero]

theorem unordered_allowed (hs : ∀ a b, p a b = p b a) {x : Fin n → E}
    (h : weight u (interaction p q) x ≠ 0) (i j : Fin n) (hij : i ≠ j) :
    p (x i) (x j) ≠ ∞ := by
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact pair_allowed h i j hlt
  · rw [hs]
    exact pair_allowed h j i hgt

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem tuple_forbidden_zero (hs : ∀ a b, p a b = p b a) {x : Fin n → E}
    (h : weight u (interaction p q) x ≠ 0) :
    (∫⁻ a, ∫⁻ b, (if a = b then (0:ℝ≥0∞) else if p a b = ∞ then 1 else 0)
      ∂fill 0 x ∂fill 0 x) = 0 := by
  have he (i j : Fin n) : (if x i = x j then (0:ℝ≥0∞) else if p (x i) (x j) = ∞ then 1 else 0) = 0 := by
    by_cases hij : i = j
    · simp [hij]
    · simp [unordered_allowed hs h i j hij]
  simp only [fill,zero_add,lintegral_finset_sum_measure,lintegral_dirac,he,Finset.sum_const_zero]

#print axioms pair_allowed
#print axioms unordered_allowed
#print axioms tuple_forbidden_zero
end Paper2.Canonical
end
