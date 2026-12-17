import Pilot.Paper1Closure.CrossRow

/-! Same-piece covariance under uniform filling and cancellation with the
normalized cross-piece row. -/
open Finset Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure.Flow
variable {d : ℕ} {u v : Grid d} {P : Grid d → Finset (Grid d)} {φ : ℝ}

def offDiag (φ : ℝ) (N b : ℕ) : ℝ :=
  ((b:ℝ)/12 - (N:ℝ)*(φ*(1-φ))) / (N * ((N:ℝ)-1))

theorem scale_lt_variance (hp : 0 < φ) (hq : φ < 1) :
    min φ (1-φ) / 12 < φ*(1-φ) := by
  by_cases h : φ ≤ 1-φ
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right (le_of_not_ge h)]
    nlinarith [mul_pos (show 0 < φ - 1/2 by linarith) (show 0 < 1-φ by linarith)]

theorem offDiag_neg (hp : 0 < φ) (hq : φ < 1) {N b : ℕ} (hn : 2 ≤ N)
    (hb : (b:ℝ) ≤ min φ (1-φ) * N) : offDiag φ N b < 0 := by
  have h : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have ht := mul_lt_mul_of_pos_right (scale_lt_variance hp hq) (zero_lt_one.trans h)
  apply div_neg_of_neg_of_pos
  · linarith
  · exact mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)

def inside (u v : Grid d) (φ : ℝ) (A : Finset (Grid d)) (x y : Grid d) : ℝ :=
  if y ∈ A then if y = x then φ*(1-φ) else offDiag φ A.card (boundarySize u v A) else 0

theorem inside_total (u v : Grid d) (φ : ℝ) {A : Finset (Grid d)} {x : Grid d}
    (hx : x ∈ A) (hn : 2 ≤ A.card) :
    (∑' y, inside u v φ A x y) = (boundarySize u v A:ℝ) / (12*A.card) := by
  have hn' : (1:ℝ) < A.card := by exact_mod_cast (show 1 < A.card by omega)
  have h0 := zero_lt_one.trans hn'
  have h1 := sub_pos.mpr hn'
  rw [tsum_eq_sum (s:=A) (fun y hy => by simp [inside,hy]),← sum_erase_add _ _ hx]
  have hs : (∑ y ∈ A.erase x, inside u v φ A x y) =
      ∑ _ ∈ A.erase x, offDiag φ A.card (boundarySize u v A) := by
    refine sum_congr rfl fun y hy => ?_
    simp only [inside,if_pos (mem_erase.mp hy).2,if_neg (mem_erase.mp hy).1]
  rw [hs,sum_const,nsmul_eq_mul,card_erase_of_mem hx,Nat.cast_sub (by omega : 1 ≤ A.card),
    Nat.cast_one,inside,if_pos hx,if_pos rfl,offDiag]
  field_simp
  ring

def uniformRow (u v : Grid d) (φ : ℝ) (P : Grid d → Finset (Grid d)) (x y : Grid d) :=
  inside u v φ (P x) x y + outside u v P x y

theorem uniformRow_sum (u v : Grid d) (φ : ℝ) (hP : ∀ x, x ∈ P x)
    (hs : ∀ x y, y ∈ P x → P y = P x) (x : Grid d) (hn : 2 ≤ (P x).card) :
    (∑' y, uniformRow u v φ P x y) = 0 := by
  have hi : Summable (inside u v φ (P x) x) :=
    summable_of_ne_finset_zero (s:=P x) (fun y hy => by simp [inside,hy])
  have he : Summable (outside u v P x) :=
    summable_of_ne_finset_zero (outside_support hP hs x)
  unfold uniformRow
  rw [hi.tsum_add he,inside_total u v φ (hP x) hn,outside_total u v hP hs x,neg_div,add_neg_cancel]

theorem uniformRow_sign (hp : 0 < φ) (hq : φ < 1) {x y : Grid d}
    (hne : y ≠ x) (hn : 2 ≤ (P x).card)
    (hb : (boundarySize u v (P x):ℝ) ≤ min φ (1-φ) * (P x).card) :
    uniformRow u v φ P x y ≤ 0 ∧ (y ∈ P x → uniformRow u v φ P x y < 0) := by
  have he := outside_nonpos u v P x y
  by_cases h : y ∈ P x
  · have ht : uniformRow u v φ P x y < 0 := by
      rw [uniformRow,inside,if_pos h,if_neg hne]
      exact add_neg_of_neg_of_nonpos (offDiag_neg hp hq hn hb) he
    exact ⟨ht.le,fun _ => ht⟩
  · simp [uniformRow,inside,h,he]

#print axioms offDiag
#print axioms scale_lt_variance
#print axioms offDiag_neg
#print axioms inside
#print axioms inside_total
#print axioms uniformRow
#print axioms uniformRow_sum
#print axioms uniformRow_sign
end Paper1.Closure.Flow
end
