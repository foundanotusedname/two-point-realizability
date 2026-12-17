import Pilot.Paper1Closure.MixedRow

/-! Entrywise bounds for finite mixtures, used once for both deterministic
and random targets. -/
open Finset
noncomputable section
namespace Paper1.Closure
variable {Ω S : Type} [Fintype Ω] [Fintype S]

def weighted (p f : Ω → ℝ) := ∑ ω, p ω * f ω

theorem weighted_add (p f g : Ω → ℝ) :
    weighted p (fun ω => f ω + g ω) = weighted p f + weighted p g := by
  simp [weighted,mul_add,sum_add_distrib]

theorem weighted_scale (p f : Ω → ℝ) (a : ℝ) :
    weighted p (fun ω => a * f ω) = a * weighted p f := by
  unfold weighted
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weighted_mono {p f g : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (h : ∀ ω, p ω ≠ 0 → f ω ≤ g ω) : weighted p f ≤ weighted p g := by
  refine sum_le_sum fun ω _ => ?_
  by_cases hz : p ω = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h ω hz) (hp ω)

theorem weighted_nonneg {p f : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ weighted p f := sum_nonneg fun ω _ => mul_nonneg (hp ω) (hf ω)

theorem weighted_cs {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f g : Ω → ℝ) :
    (weighted p (fun ω => f ω * g ω))^2 ≤
      weighted p (fun ω => f ω ^ 2) * weighted p (fun ω => g ω ^ 2) := by
  apply scalar_cs (weighted_nonneg hp fun _ => sq_nonneg _)
  intro t
  unfold weighted
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro ω _
  convert mul_nonneg (hp ω) (sq_nonneg (f ω - t * g ω)) using 1
  ring

theorem weighted_abs {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → ℝ) :
    |weighted p f| ≤ weighted p (fun ω => |f ω|) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun ω _ => by rw [abs_mul,abs_of_nonneg (hp ω)]

theorem weighted_sum (p : Ω → ℝ) (F : Ω → S → ℝ) :
    (∑ i, weighted p (fun ω => F ω i)) = weighted p (fun ω => ∑ i, F ω i) := by
  unfold weighted
  simp_rw [mul_sum]
  rw [sum_comm]

theorem weighted_matrix {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (D : Ω → S → S → ℝ) :
    (∑ i, ∑ j, |weighted p (fun ω => D ω i j)|) ≤
      weighted p (fun ω => ∑ i, ∑ j, |D ω i j|) := by
  calc
    _ ≤ ∑ i, ∑ j, weighted p (fun ω => |D ω i j|) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => weighted_abs hp _
    _ = _ := by
      have he (i : S) := weighted_sum p (fun ω j => |D ω i j|)
      simp_rw [he]
      exact weighted_sum p (fun ω i => ∑ j, |D ω i j|)

theorem weighted_row {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → ℝ) (Y : Ω → S → ℝ)
    {L : ℝ} (h : ∀ u : S → ℝ, (∀ i, |u i| ≤ 1) →
      weighted p (fun ω => (∑ i, u i * Y ω i)^2) ≤ L) :
    (∑ j, |weighted p (fun ω => f ω * Y ω j)|)^2 ≤ weighted p (fun ω => f ω ^ 2) * L := by
  let c := fun j => weighted p (fun ω => f ω * Y ω j)
  let u := fun j => if 0 ≤ c j then (1:ℝ) else -1
  have hu (j) : |u j| ≤ 1 := by unfold u; split <;> norm_num
  let g := fun ω => ∑ j, u j * Y ω j
  have he : weighted p (fun ω => f ω * g ω) = ∑ j, |c j| := by
    have he' (ω) : f ω * g ω = ∑ j, u j * (f ω * Y ω j) := by
      unfold g
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp_rw [he']
    rw [← weighted_sum p (fun ω j => u j * (f ω * Y ω j))]
    refine sum_congr rfl fun j _ => ?_
    rw [weighted_scale]
    change u j * c j = |c j|
    unfold u
    split
    next h0 => rw [one_mul,abs_of_nonneg h0]
    next h0 => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h0)]
  change (∑ j, |c j|)^2 ≤ _
  rw [← he]
  exact (weighted_cs hp f g).trans (mul_le_mul_of_nonneg_left (h u hu)
    (weighted_nonneg hp fun _ => sq_nonneg _))

#print axioms weighted
#print axioms weighted_add
#print axioms weighted_scale
#print axioms weighted_mono
#print axioms weighted_nonneg
#print axioms weighted_cs
#print axioms weighted_abs
#print axioms weighted_sum
#print axioms weighted_matrix
#print axioms weighted_row
end Paper1.Closure
end
