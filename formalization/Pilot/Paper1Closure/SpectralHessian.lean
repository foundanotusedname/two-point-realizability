import Pilot.Paper1Closure.StrictSpectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The Hessian is defined here by its actual iterated coordinate derivatives. -/
open Finset Paper1Full.Resampling Paper1.Boxes.OldGroups
noncomputable section
namespace Paper1.Closure.Spectral
variable {d : ℕ} {C : Grid d → ℝ} {A : Finset (Grid d)}

def unitVec (i : Fin d) : Fin d → ℝ := fun j => if j = i then 1 else 0

theorem dot_move (h : Grid d) (v : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    dot h (v + t • unitVec i) = dot h v + t * h i := by
  have he : dot h (unitVec i) = h i := by simp [dot,unitVec]
  rw [← he,← dot_smul]
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

def coordDeriv (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (x + t • unitVec i)) 0

def hessian (C : Grid d → ℝ) (A : Finset (Grid d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => coordDeriv j (coordDeriv i (cosineSum C A)) 0

theorem partial_cosine (C : Grid d → ℝ) (A : Finset (Grid d)) (i : Fin d) (v : Fin d → ℝ) :
    coordDeriv i (cosineSum C A) v = ∑ h ∈ A, C h * (-Real.sin (dot h v) * h i) := by
  unfold coordDeriv
  apply HasDerivAt.deriv
  simp only [cosineSum,dot_move]
  apply HasDerivAt.sum
  intro h _
  have ht : HasDerivAt (fun t : ℝ => dot h v + t * h i) (h i : ℝ) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (h i : ℝ)).const_add (dot h v)
  simpa only [zero_mul,add_zero] using ht.cos.const_mul (C h)

theorem hessian_entry (C : Grid d → ℝ) (A : Finset (Grid d)) (i j : Fin d) :
    hessian C A i j = ∑ h ∈ A, -C h * h i * h j := by
  change deriv (fun t : ℝ => coordDeriv i (cosineSum C A) (0 + t • unitVec j)) 0 = _
  simp only [partial_cosine,zero_add,dot_smul,show ∀ h : Grid d, dot h (unitVec j) = h j by simp [dot,unitVec]]
  apply HasDerivAt.deriv
  apply HasDerivAt.sum
  intro h _
  have ht : HasDerivAt (fun t : ℝ => t * h j) (h j : ℝ) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (h j : ℝ)
  rw [show -C h * h i * h j = C h * (-(1 * (h j:ℝ)) * h i) by ring]
  simpa only [zero_mul,Real.cos_zero] using (ht.sin.neg.mul_const (h i : ℝ)).const_mul (C h)

theorem hessian_action (C : Grid d → ℝ) (A : Finset (Grid d)) (v : Fin d → ℝ) (i : Fin d) :
    Matrix.mulVec (hessian C A) v i = ∑ h ∈ A, -C h * h i * dot h v := by
  simp only [Matrix.mulVec,dotProduct,hessian_entry,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [dot,mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

theorem hessian_form (C : Grid d → ℝ) (A : Finset (Grid d)) (v : Fin d → ℝ) :
    dotProduct (star v) (Matrix.mulVec (hessian C A) v) = ∑ h ∈ A, -C h * dot h v ^ 2 := by
  simp only [dotProduct,star_trivial,hessian_action,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sq,← mul_assoc,show -C h * dot h v * dot h v = (-C h * dot h v) * ∑ i, (h i:ℝ) * v i from rfl,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem hessian_posDef (hs : ∀ h, h ∉ A → C h = 0) (hn : ∀ h, h ≠ 0 → C h ≤ 0)
    (ha : ∀ i : Fin d, C (axis d i.val) < 0) : (hessian C A).PosDef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,hessian_entry]
    refine sum_congr rfl fun h _ => ?_
    ring
  · intro v hv
    rw [hessian_form]
    obtain ⟨i,hi⟩ := direction_index hv
    exact positive_sum hs hn ha (fun h => dot h v ^ 2) (by simp [dot]) (fun _ => sq_nonneg _)
      (i:=i) (by simpa only [dot_unit] using sq_pos_of_ne_zero hi)

#print axioms unitVec
#print axioms dot_move
#print axioms coordDeriv
#print axioms hessian
#print axioms partial_cosine
#print axioms hessian_entry
#print axioms hessian_action
#print axioms hessian_form
#print axioms hessian_posDef
end Paper1.Closure.Spectral
end
