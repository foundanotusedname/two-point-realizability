import Pilot.Paper1Tail.PlanarStage

/-! Bottom-cell counts are sums of four integer outputs. Both the error
bound and feasibility hold for every realization of all marks. -/
open Finset
noncomputable section
namespace Paper1Tail.Planar
variable {I : Type} (k : ℕ) (L : I → ℕ) (P : I → Finset I)
  (β : I → I → ℝ) (b V : I → ℝ)

def count (A : Finset I) (ω : I → ℝ) :=
  ∑ i ∈ A, (load k L P β b V i ω + noise k L P β b V i ω)

def budget (k D : ℕ) : ℝ := 4*((D:ℝ)+1)*((k:ℝ)+1)

theorem count_integer (h : Layered L P) (A : Finset I) (ω : I → ℝ) :
    ∃ z : ℤ, count k L P β b V A ω = (z:ℝ) := by
  choose z hz using fun i => noise_integer k L P β b V h i ω
  exact ⟨∑ i ∈ A, z i, by simp only [count,hz,Int.cast_sum]⟩

theorem count_bound (A : Finset I) (ha : A.card = 4) {n D : ℕ} {φ : ℝ}
    (hb : ∀ i ∈ A, b i = φ * n / 4) (hd : ∀ i ∈ A, (P i).card ≤ D)
    (hβ : ∀ i ∈ A, ∀ j ∈ P i, |β j i| ≤ 1) (ω : I → ℝ) :
    |count k L P β b V A ω - φ * n| ≤ budget k D := by
  let ξ := noise k L P β b V
  have he : count k L P β b V A ω - φ * n =
      ∑ i ∈ A, (ξ i ω - ∑ j ∈ P i, β j i * ξ j ω) := by
    have hs : φ * n = ∑ i ∈ A, b i := by
      rw [sum_congr rfl hb,sum_const,ha,nsmul_eq_mul]
      norm_num
      ring
    rw [count,hs,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold load ξ; ring
  rw [he]
  have hξ := noise_bound k L P β b V
  calc
    _ ≤ ∑ _i ∈ A, (((k:ℝ)+1) + D*((k:ℝ)+1)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      refine (abs_sub _ _).trans (add_le_add (hξ i ω) ?_)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ P i, ((k:ℝ)+1) := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hβ i hi j hj)).trans (hξ j ω)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i hi) (by positivity)
    _ = _ := by rw [sum_const,ha,nsmul_eq_mul]; unfold budget; push_cast; ring

theorem count_feasible (h : Layered L P) (A : Finset I) (ha : A.card = 4) {n D : ℕ} {φ : ℝ}
    (hb : ∀ i ∈ A, b i = φ * n / 4) (hd : ∀ i ∈ A, (P i).card ≤ D)
    (hβ : ∀ i ∈ A, ∀ j ∈ P i, |β j i| ≤ 1)
    (hn : budget k D + 1 < min φ (1-φ) * n) (ω : I → ℝ) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ count k L P β b V A ω = (m:ℝ) := by
  obtain ⟨z,hz⟩ := count_integer k L P β b V h A ω
  have hs := abs_le.mp (count_bound k L P β b V A ha hb hd hβ ω)
  have hl := hn.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  have hr := hn.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have h0 : 0 < z := by exact_mod_cast (show (0:ℝ) < z by linarith)
  have h1 : z < (n:ℤ) := by exact_mod_cast (show (z:ℝ) < n by linarith)
  exact ⟨z.toNat,by omega,by omega,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg h0.le]⟩

#print axioms count_integer
#print axioms count_bound
#print axioms count_feasible
end Paper1Tail.Planar
end
