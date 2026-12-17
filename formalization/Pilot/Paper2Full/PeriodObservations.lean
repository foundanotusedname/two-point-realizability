import Pilot.Paper2Full.PeriodTuple
import Pilot.Paper2Full.PeriodCenters

/-!
# All interior factorial tests of the independent-cell sample

The observed statistic is exactly the one from the uncut sample, including
for non-linear transforms such as a Laplace test.
-/

open Set Matrix
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1500000

variable {d p k : Type} [Fintype d] [DecidableEq d] [Fintype k] {K : ℕ}

omit [DecidableEq d] in
theorem injective_at_phase {V : Matrix d (d ⊕ p) ℝ} (hi : Function.Injective (point V 0))
    (u : d → ℝ) : Function.Injective (point V u) := by
  have he (b : p × (d → ℤ)) : point V u b = point V 0 b + basis V *ᵥ u := by
    rw [point, point, add_zero, mulVec_add, add_right_comm]
  intro x y h
  rw [he, he, add_left_inj] at h
  exact hi h

theorem interior_statistic (X : (d → Fin K) → Set (d → ℝ))
    (hx : ∀ c, ∀ C : Set (d → ℝ), IsCompact C → (X c ∩ C).Finite)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hK : 0 < K)
    (c : d → Fin K) {u : d → ℝ} (hu : u ∈ safe d (2*r/a))
    {f : (k → d → ℝ) → ℝ} (hs : ∀ y, f y ≠ 0 → ∀ j i, |y j i| ≤ r) (g : ℝ → ℝ) :
    g (factorial f (arrayMatrix (fun b => sampleCell a (X b) (hx b)) a) (centerPhase c u)) =
    g (observable f {y | (fun i => a * u i + y i) ∈ X c}) := by
  let Y (b : d → Fin K) := sampleCell a (X b) (hx b)
  have hy (b : d → Fin K) (y : d → ℝ) (h : y ∈ Y b) : y ∈ tile a 0 := by
    change y ∈ (finite_tile_sample a (X b) (hx b)).toFinset at h
    exact ((finite_tile_sample a (X b) (hx b)).mem_toFinset.mp h).2
  have hinj := injective_at_phase (array_injective Y ha hK hy) (centerPhase c u)
  apply congrArg g
  rw [factorial_observable f _ _ hinj]
  exact observable_congr (S := {y : d → ℝ | ∀ i, |y i| ≤ r}) hs
    (fun _ h => interior_membership X hx ha hr hK c hu h)

#print axioms injective_at_phase
#print axioms interior_statistic

end Paper2.Period
