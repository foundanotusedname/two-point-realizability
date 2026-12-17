import Pilot.Paper2Full.RadialAssignments

/-! Lower bound on the actual grand canonical partition series by the
contribution of configurations with one particle in each prescribed cell. -/
open Set MeasureTheory Paper2.FiniteGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
variable {E : Type} [MeasurableSpace E] {n : ℕ} {μ : Measure E} [IsFiniteMeasure μ]
  {A : Fin n → Set E} {K : E → E → ℝ≥0∞} {a : ℝ≥0∞}

omit [MeasurableSpace E] in
theorem cell_weight_one (hK : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, K x y = 1)
    {x : Fin n → E} (hx : x ∈ ⋃ σ, assignment A σ) : weight (fun _ => 1) K x = 1 := by
  obtain ⟨σ,hσ⟩ := mem_iUnion.mp hx
  unfold weight pairs
  simp only [Finset.prod_const_one,one_mul]
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  split_ifs with hij
  · exact hK _ _ (σ.injective.ne hij.ne) _ (hσ i (mem_univ _)) _ (hσ j (mem_univ _))
  · rfl

theorem cell_integral (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hm : ∀ i, μ (A i) = a)
    (hK : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, K x y = 1) :
    (n.factorial : ℝ≥0∞) * a^n ≤ ∫⁻ x, weight (fun _ => 1) K x ∂tuples μ n := by
  let T := ⋃ σ, assignment A σ
  have ht : MeasurableSet T := MeasurableSet.iUnion (assignment_meas ha)
  rw [← assignments_volume ha hd hm,← lintegral_indicator_one ht]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx,Pi.one_apply,cell_weight_one hK hx]
  · rw [indicator_of_not_mem hx]
    exact zero_le _

theorem cell_partition (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (hm : ∀ i, μ (A i) = a)
    (hK : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, K x y = 1) (z : ℝ≥0∞) :
    (z*a)^n ≤ partition μ z (fun _ => 1) K := by
  have h0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have ht : (n.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc
    (z*a)^n = coeff z n * ((n.factorial : ℝ≥0∞) * a^n) := by
      rw [mul_pow,coeff,← mul_assoc,ENNReal.div_mul_cancel h0 ht]
    _ ≤ coeff z n * ∫⁻ x, weight (fun _ => 1) K x ∂tuples μ n :=
      mul_le_mul' le_rfl (cell_integral ha hd hm hK)
    _ ≤ partition μ z (fun _ => 1) K := by
      unfold partition
      exact ENNReal.le_tsum (f:=fun k => coeff z k * ∫⁻ x, weight (fun _ => 1) K x ∂tuples μ k) n

#print axioms cell_weight_one
#print axioms cell_integral
#print axioms cell_partition
end Paper2.Selection
end
