import Pilot.Paper2Full.FiniteGNZ
import Mathlib.Data.Fintype.Perm

/-! Ordered tuples in pairwise disjoint cells. The permutation count
is exact, including an empty family of cells. -/
open Set MeasureTheory Paper2.FiniteGNZ
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
variable {E : Type} [MeasurableSpace E] {n : ℕ}

def assignment (A : Fin n → Set E) (σ : Equiv.Perm (Fin n)) : Set (Fin n → E) :=
  Set.univ.pi (fun i => A (σ i))

theorem assignment_meas {A : Fin n → Set E} (ha : ∀ i, MeasurableSet (A i)) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (assignment A σ) :=
  MeasurableSet.univ_pi fun i => ha (σ i)

omit [MeasurableSpace E] in
theorem assignment_disjoint {A : Fin n → Set E} (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Pairwise (fun σ τ => Disjoint (assignment A σ) (assignment A τ)) := by
  intro σ τ hne
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  apply hne
  apply Equiv.ext
  intro i
  by_contra h
  exact Set.disjoint_left.mp (hd h) (hx i (mem_univ _)) (hy i (mem_univ _))

theorem assignment_volume {μ : Measure E} [IsFiniteMeasure μ] {A : Fin n → Set E}
    {a : ℝ≥0∞} (h : ∀ i, μ (A i) = a) (σ : Equiv.Perm (Fin n)) :
    tuples μ n (assignment A σ) = a^n := by
  unfold assignment tuples
  rw [Measure.pi_pi]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem assignments_volume {μ : Measure E} [IsFiniteMeasure μ] {A : Fin n → Set E}
    (ha : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    {a : ℝ≥0∞} (h : ∀ i, μ (A i) = a) :
    tuples μ n (⋃ σ, assignment A σ) = (n.factorial : ℝ≥0∞) * a^n := by
  rw [measure_iUnion (assignment_disjoint hd) (assignment_meas ha),tsum_fintype]
  simp only [assignment_volume h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_perm,Fintype.card_fin]

#print axioms assignment_meas
#print axioms assignment_disjoint
#print axioms assignment_volume
#print axioms assignments_volume
end Paper2.Selection
end
