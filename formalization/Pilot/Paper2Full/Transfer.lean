import Mathlib
open Matrix
noncomputable section
namespace Paper2.Lattice

/-- An invertible finite-state transfer operator cannot support a nonzero
autocorrelation at lag zero which vanishes at every sufficiently large lag. -/
theorem backward {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (P : E ≃ₗ[ℝ] E) (L : E →ₗ[ℝ] ℝ) (f : E) (N : ℕ)
    (h : ∀ k ≥ N, L (P^[k] f) = 0) : L f = 0 := by
  let y := fun k : ℕ => P^[N+k] f
  let S := Submodule.span ℝ (Set.range y)
  have hK : S ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact h (N+k) (by omega)
  have hL : S.map P.toLinearMap ≤ S := by
    unfold S
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k+1, by simp [y, ← add_assoc, Function.iterate_succ_apply']⟩
  have hS : S.map P.toLinearMap = S :=
    Submodule.eq_of_le_of_finrank_eq hL (P.finrank_map_eq S)
  have hstep (x : E) (hx : P x ∈ S) : x ∈ S := by
    rw [← hS] at hx
    obtain ⟨z,hz,he⟩ := hx
    exact (P.injective he) ▸ hz
  have descend (k : ℕ) : P^[k] f ∈ S → f ∈ S := by
    induction k with
    | zero => intro h0; exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fun h0 => ih (hstep _ h0)
  exact hK (descend N (Submodule.subset_span ⟨0, rfl⟩))

theorem transfer_obstruction {ι : Type} [Fintype ι] (P : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (π f : ι → ℝ) (hπ : ∑ i, π i = 1) (hf : ∀ i, f i ^ 2 = 1) (N : ℕ) :
    ∃ k ≥ N, (∑ i, π i * f i * (P^[k] f) i) ≠ 0 := by
  by_contra! h
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, π i * f i * x i
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  have H := backward P L f N h
  change (∑ i, π i * f i * f i) = 0 at H
  simp only [mul_assoc, ← sq, hf, mul_one, hπ] at H
  exact one_ne_zero H

/-- Conditional flip comparison using the probabilities of equal and alternating triples. -/
theorem flip_cost (s B a b c : ℝ)
    (hab : a = -s/2) (hbc : b = -s/2) (hac : c = 0)
    (hflip : (1-a-b+c)/4 ≤ Real.exp B * ((1+a+b+c)/4)) :
    1+s ≤ Real.exp B * (1-s) := by
  subst a b c
  linarith

/-- At the dimer endpoint, bilateral odd-interval balance forces
one of the two periodic pairings, pointwise. -/
theorem dimer_phase (S : ℤ → ℤ) (h : ∀ i j : ℤ, |S (2*i) - S (2*j+1)| = 1) :
    (∀ i, S (2*i) = S 0) ∨ (∀ j, S (2*j+1) = S 1) := by
  by_cases h0 : ∀ i, S (2*i) = S 0
  · exact Or.inl h0
  push_neg at h0
  obtain ⟨i,hi⟩ := h0
  right
  intro j
  have h1 := h i j
  have h2 := h 0 j
  have h3 := h i 0
  have h4 := h 0 0
  simp only [mul_zero,zero_add,abs_eq (by omega : (0:ℤ) ≤ 1)] at h1 h2 h3 h4
  omega

#print axioms backward
#print axioms transfer_obstruction
#print axioms flip_cost
#print axioms dimer_phase
end Paper2.Lattice
