import Std

namespace TP.ErgodicA17

/-- The conditional 2 by 2 table in (P3), in common signed mass units.
    A positive or negative change preserves both fair marginals. -/
theorem fair_square (a d : Int) (h1 : -a ≤ d) (h2 : d ≤ a) :
    0 ≤ a+d ∧ 0 ≤ a-d ∧
    (a+d)+(a-d) = 2*a ∧ (a-d)+(a+d) = 2*a ∧
    (a+d)-(a-d)-(a-d)+(a+d) = 4*d := by omega

/-- Scalar evaluation of the four terms after normalization, on a test
    function. The two independent middle shifts have identical integrals. -/
theorem unfilter (base h t kt kkt : Int) :
    (base + (h-t+2*kt-kkt)) + (t-kt-kt+kkt) = base + h := by omega

/-- Exact update of a moving target (E17, equation 5) after clearing
    the denominators. The correction has weight p/q. -/
theorem update_target (p q x y d u : Int)
    (h : p*(u-x) = q*(y-x) - (q-p)*d) :
    (q-p)*(x+d) + p*u = q*y := by
  rw [Int.mul_sub p u x, Int.mul_sub q y x] at h
  rw [Int.mul_add, Int.sub_mul q p x]
  omega

/-- One stage at common integer scale. A current variance v and a
    next-stage allowance 10*t fit inside the same cap after the update. -/
theorem variance_step (v nextVar t nextT cap : Nat)
    (hv : v + 10*t ≤ cap) (ht : 2*nextT ≤ t)
    (h : nextVar ≤ v + 5*t) : nextVar + 10*nextT ≤ cap := by omega

/-- On adding a new exceptional region, retention loses at most the
    unconditioned upper bound times that region's mass. -/
theorem retention_step (p v n t r : Nat) (hv : v ≤ p)
    (h : v*n ≤ r + v*t) : v*n ≤ r + p*t := by
  have ht := Nat.mul_le_mul_right t hv
  omega

/-- Propagate a common first/second-moment retention factor. -/
theorem square_retention (s n : Nat) (h : s ≤ n) :
    s*s ≤ s*n := Nat.mul_le_mul_left s h

/-- Absolute shell error bound in units of beta/32 for (5). -/
theorem budget (old tail newTail seam : Nat)
    (h : old ≤ 4) (a : tail ≤ 2) (b : newTail ≤ 1) (c : seam ≤ 2) :
    old + tail + newTail + seam < 32 := by omega

#print axioms fair_square
#print axioms unfilter
#print axioms update_target
#print axioms variance_step
#print axioms retention_step
#print axioms square_retention
#print axioms budget

end TP.ErgodicA17
