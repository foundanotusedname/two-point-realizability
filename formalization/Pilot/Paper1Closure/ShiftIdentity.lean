import Pilot.Paper1Closure.ShiftLaw
import Pilot.Paper1Closure.Contraction

/-! The matrix projection is exactly the two-site average for the common cyclic shift. -/
open Finset Paper1.Boxes Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {d n : ℕ} [NeZero n]

def pairMatrix (φ : ℝ) (X : Finset (Site d n)) (x y : Site d n) : ℝ :=
  (occ x X - φ) * (occ y X - φ)

def displacement (h : Grid d) (D : Site d n → Site d n → ℝ) : ℝ :=
  (∑ x, ∑ y, if diff x y = h then D x y else 0) / (n:ℝ)^d

theorem shifted_pairs (h : Grid d) (φ : ℝ) (X : Finset (Site d n)) (t : Site d n) :
    displacement h (pairMatrix φ (translateSet t X)) =
      (∑ x, ∑ y, if diff (x+t) (y+t) = h then pairMatrix φ X x y else 0) / (n:ℝ)^d := by
  unfold displacement
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun y => ?_
  change _ = if diff (x+t) (y+t) = h then pairMatrix φ (translateSet t X) (x+t) (y+t) else 0
  simp only [pairMatrix,translate_occ]

theorem projection_identity (h : Grid d) (φ : ℝ) (X : Finset (Site d n)) :
    avg (shiftLaw X) (fun Y => displacement h (pairMatrix φ Y)) =
      projectBox (pairMatrix φ X) h := by
  rw [shift_expected,projectBox]
  simp_rw [shifted_pairs]
  congr 1
  unfold shiftedWeight
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul,ite_mul,one_mul,zero_mul]
  apply congrArg (fun z : ℝ => z / (n:ℝ)^d)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [NeZero n] in
theorem avg_project {S : Type} [Fintype S] (p : Finset S → ℝ)
    (D : Finset S → Site d n → Site d n → ℝ) (h : Grid d) :
    avg p (fun X => projectBox (D X) h) = projectBox (fun x y => avg p (fun X => D X x y)) h := by
  unfold avg projectBox
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  exact sum_congr rfl fun X _ => mul_left_comm _ _ _

theorem corrected_projection (h : Grid d) (φ : ℝ) (X : Finset (Site d n)) (k : ℕ) :
    avg (correctedLaw X k) (fun Y => displacement h (pairMatrix φ Y)) =
      projectBox (fun x y => avg (editLaw X k) (fun U => pairMatrix φ (correct X k U) x y)) h := by
  rw [corrected_avg]
  simp_rw [projection_identity]
  exact avg_project _ (fun U => pairMatrix φ (correct X k U)) h

#print axioms pairMatrix
#print axioms displacement
#print axioms shifted_pairs
#print axioms projection_identity
#print axioms avg_project
#print axioms corrected_projection
end Paper1.Closure
end
