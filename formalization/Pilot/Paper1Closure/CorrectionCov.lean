import Pilot.Paper1Closure.CorrectionMean

/-! Conditional noise covariance for the actual deletion or insertion rule. -/
open Paper1.Boxes Finset
noncomputable section
namespace Paper1.Closure
variable {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}

def noise (X : Finset S) (k : ℕ) (i j : S) : ℝ :=
  avg (editLaw X k) (fun U => (occ i (correct X k U) - occ i X) *
      (occ j (correct X k U) - occ j X)) - drift X k i * drift X k j

theorem noise_out_left (X : Finset S) (k : ℕ) (i j : S) (hi : i ∉ pool X k) :
    noise X k i j = 0 := by
  simp [noise,avg,correction_change,selected_occ,drift,hi]

theorem noise_out_right (X : Finset S) (k : ℕ) (i j : S) (hj : j ∉ pool X k) :
    noise X k i j = 0 := by
  simp [noise,avg,correction_change,selected_occ,drift,hj]

theorem noise_in (X : Finset S) (k : ℕ) (i j : ↥(pool X k)) :
    noise X k i.val j.val = selectionCov (edits X k) i j := by
  have he (a b : ℝ) : direction X k * a * (direction X k * b) = a * b := by
    unfold direction
    split <;> ring
  have hh (i : ↥(pool X k)) (U : Finset ↥(pool X k)) :
      occ i.val (correct X k U) - occ i.val X = direction X k * occ i U := by
    rw [correction_change,selected_occ,dif_pos i.property]
  unfold noise selectionCov
  simp_rw [hh,he]
  rw [drift,if_pos i.property,drift,if_pos j.property,he,sq]
  rfl

omit [DecidableEq S] in
theorem restrict_sum (A : Finset S) (f : S → ℝ) (h : ∀ i, i ∉ A → f i = 0) :
    (∑ i, f i) = ∑ i : ↥A, f i.val := by
  calc
    _ = ∑ i ∈ A, f i := (sum_subset (subset_univ A) (fun i _ hi => h i hi)).symm
    _ = ∑ i : ↥A, f i.val := (sum_attach A f).symm

theorem noise_bound (X : Finset S) (hk : k ≤ Fintype.card S) :
    (∑ i, ∑ j, |noise X k i j|) ≤ 2 * |(X.card:ℝ) - k| := by
  rw [← edits_abs]
  apply le_trans _ (selection_noise_bound (pool_available X hk))
  apply le_of_eq
  rw [restrict_sum (pool X k) (fun i => ∑ j, |noise X k i j|)
    (fun i hi => by simp [noise_out_left X k i _ hi])]
  refine sum_congr rfl fun i _ => ?_
  rw [restrict_sum (pool X k) (fun j => |noise X k i.val j|)
    (fun j hj => by simp only [noise_out_right X k _ _ hj,abs_zero])]
  exact sum_congr rfl fun j _ => congrArg abs (noise_in X k i j)

theorem correction_pair (X : Finset S) (hk : k ≤ Fintype.card S) (i j : S) (φ : ℝ) :
    avg (editLaw X k) (fun U => (occ i (correct X k U) - φ) * (occ j (correct X k U) - φ)) =
      (occ i X - φ) * (occ j X - φ) + drift X k i * (occ j X - φ) +
      drift X k j * (occ i X - φ) + drift X k i * drift X k j + noise X k i j := by
  let p := editLaw X k
  have hm : avg p (fun _ => 1) = 1 := (edit_probability X hk).2.1
  unfold noise
  rw [show ∀ a b c d e : ℝ, a + b + c + d + (e - d) = a + b + c + e by intros;ring]
  rw [← drift_mean X hk i,← drift_mean X hk j]
  conv_rhs => lhs;lhs;lhs;rw [← one_mul ((occ i X - φ) * (occ j X - φ)),← hm]
  unfold avg p
  rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  ring

#print axioms noise
#print axioms noise_out_left
#print axioms noise_out_right
#print axioms noise_in
#print axioms restrict_sum
#print axioms noise_bound
#print axioms correction_pair
end Paper1.Closure
end
