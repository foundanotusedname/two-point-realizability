import Pilot.Paper1Closure.MatrixParts

/-! Entrywise covariance perturbation from the actual conditional distribution
on corrected binary sets. The unshifted matrix is prior to cyclic averaging. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {Ω S : Type} [Fintype Ω] [Fintype S] [DecidableEq S]
variable {p : Ω → ℝ} {X : Ω → Finset S} {k : Ω → ℕ} {t α L : ℝ}

def before (p : Ω → ℝ) (X : Ω → Finset S) (φ : ℝ) (i j : S) :=
  weighted p fun ω => (occ i (X ω) - φ) * (occ j (X ω) - φ)

def after (p : Ω → ℝ) (X : Ω → Finset S) (k : Ω → ℕ) (φ : ℝ) (i j : S) :=
  weighted p fun ω => avg (editLaw (X ω) (k ω)) fun U =>
    (occ i (correct (X ω) (k ω) U) - φ) * (occ j (correct (X ω) (k ω) U) - φ)

def mixedTerm (p : Ω → ℝ) (X : Ω → Finset S) (k : Ω → ℕ) (φ : ℝ) (i j : S) :=
  weighted p fun ω => drift (X ω) (k ω) i * (occ j (X ω) - φ)

theorem matrix_parts (hk : ∀ ω, p ω ≠ 0 → k ω ≤ Fintype.card S) (X : Ω → Finset S)
    (φ : ℝ) (i j : S) :
    after p X k φ i j - before p X φ i j = mixedTerm p X k φ i j + mixedTerm p X k φ j i +
      weighted p (fun ω => drift (X ω) (k ω) i * drift (X ω) (k ω) j) +
      weighted p (fun ω => noise (X ω) (k ω) i j) := by
  unfold after before mixedTerm weighted
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : p ω = 0
  · simp [h]
  dsimp only
  rw [correction_pair (X ω) (hk ω h)]
  ring

theorem real_four_abs (a b c e : ℝ) : |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

theorem matrix_normalize {N : ℝ} (hN : 0 < N) (a : ℝ) :
    (N*a + N*a + N*t + 2*Real.sqrt (N*t)) / N =
      2*a + t + 2*Real.sqrt (t/N) := by
  have he : Real.sqrt (N*t) = N * Real.sqrt (t/N) := by
    have hmul : N*t = N^2*(t/N) := by field_simp; ring
    rw [hmul,Real.sqrt_mul (sq_nonneg N),Real.sqrt_sq hN.le]
  rw [he]
  field_simp
  ring

theorem matrix_estimate (hp : ∀ ω, 0 ≤ p ω) (hm : weighted p (fun _ => 1) = 1)
    (ha : 0 < α) (hS : 0 < Fintype.card S) (hk : ∀ ω, p ω ≠ 0 → k ω ≤ Fintype.card S)
    (hl : ∀ ω, p ω ≠ 0 → α * Fintype.card S / 2 ≤ (k ω:ℝ))
    (hu : ∀ ω, p ω ≠ 0 → (k ω:ℝ) ≤ (1 - α/2) * Fintype.card S)
    (ht : weighted p (fun ω => gap X k ω ^ 2) ≤ Fintype.card S * t)
    (hL : 0 ≤ L) (ht0 : 0 ≤ t) (φ : ℝ)
    (h : ∀ u : S → ℝ, (∀ i, |u i| ≤ 1) →
      weighted p (fun ω => (∑ i, u i * (occ i (X ω) - φ))^2) ≤ Fintype.card S * L) :
    (∑ i, ∑ j, |after p X k φ i j - before p X φ i j|) / Fintype.card S ≤
      4/α * Real.sqrt (L*t) + t + 2 * Real.sqrt (t / Fintype.card S) := by
  let A := mixedTerm p X k φ
  let B := fun i j => weighted p (fun ω => drift (X ω) (k ω) i * drift (X ω) (k ω) j)
  let R := fun i j => weighted p (fun ω => noise (X ω) (k ω) i j)
  have hh : (∑ i, ∑ j, |after p X k φ i j - before p X φ i j|) ≤
      ∑ i, ∑ j, (|A i j| + |A j i| + |B i j| + |R i j|) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [matrix_parts hk]
    exact real_four_abs _ _ _ _
  simp only [sum_add_distrib] at hh
  have he : (∑ i, ∑ j, |A j i|) = ∑ i, ∑ j, |A i j| := sum_comm
  rw [he] at hh
  have h1 := mixed_bound hp ha hS hl hu ht hL ht0 (fun ω i => occ i (X ω) - φ) h
  have h2 := expected_drift hp hk ht
  have h3 := expected_noise hp hm hk ht
  have h4 := hh.trans (add_le_add (add_le_add (add_le_add h1 h1) h2) h3)
  apply (div_le_div_of_nonneg_right h4 (Nat.cast_nonneg _)).trans_eq
  rw [matrix_normalize (by exact_mod_cast hS)]
  ring

#print axioms before
#print axioms after
#print axioms mixedTerm
#print axioms matrix_parts
#print axioms real_four_abs
#print axioms matrix_normalize
#print axioms matrix_estimate
end Paper1.Closure
end
