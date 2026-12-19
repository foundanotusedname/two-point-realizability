import Std
namespace TP.TransportA15

/-- Triangular multiplicity of a short horizontal step. -/
def tent (m j : Int) : Int := max 0 (m - max j (-j))

/-- Coefficient at every translated atom of twice the measure in (T10). -/
theorem long_step (m j : Int) (hm : 0 < m) :
    2 * tent m j - tent m (j-1) - tent m (j+1) =
    if j = 0 then 2 else if j = -m ∨ j = m then -1 else 0 := by
  unfold tent
  split
  · omega
  · split <;> omega

/-- Each open wing has weights 1 through m-1. -/
def wing : Nat → Nat
  | 0 => 0
  | n+1 => wing n + n

theorem total_cost (m : Nat) : 2 * wing m + m = m*m := by
  induction m with
  | zero => decide
  | succ n ih =>
    rw [wing, Nat.succ_mul n (n+1), Nat.mul_succ n n]
    omega

/-- Twice the signed excess of the central atom under a fair pair
    with joint weights (p,q,q,p), in integer mass units.
    The signed product sum is 2*p - 2*q. -/
theorem fair_pair (p q : Int) :
    2*(2*p - (p+q)) = 2*p - 2*q ∧
    4*q - 2*(p+q) = -(2*p - 2*q) := by omega

/-- Conditional isolation compensation, with denominators cleared.
    The proposal weight is four times the requested absolute mass. -/
theorem isolation (t n : Nat) (h : n ≤ 2*t) (x : Nat) :
    x*n ≤ 2*(x*t) ∧ (4*x)*t*n = (2*x)*(2*t)*n := by
  constructor
  · have k := Nat.mul_le_mul_left x h
    rw [← Nat.mul_assoc, Nat.mul_comm x 2, Nat.mul_assoc] at k
    exact k
  · rw [← Nat.mul_assoc (2*x) 2 t, Nat.mul_comm (2*x) 2,
        ← Nat.mul_assoc 2 2 x]

#print axioms long_step
#print axioms total_cost
#print axioms fair_pair
#print axioms isolation
end TP.TransportA15
