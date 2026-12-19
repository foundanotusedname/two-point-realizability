import TwoPoint.Law
namespace TP.EndpointA14

/-- Off the exceptional endpoints, the possible row lags when
    b = floor (t / A) are precisely floor(b/2)+1 through b. -/
def eligible (b k : Nat) : Prop := b < 2*k ∧ k ≤ b

theorem interval (b k : Nat) :
    eligible b k ↔ b / 2 + 1 ≤ k ∧ k ≤ b := by
  unfold eligible
  omega

theorem multiplicity (b k : Nat) (a : eligible b k) :
    0 < b-b/2 ∧ k ≤ 2*(b-b/2) := by
  unfold eligible at a
  omega

/-- Uniform version of k/N ≤ 2 for a finite list of contributions.
    Input a is a nonnegative upper bound on an absolute sample.
    Input u is at most k*a/N, with denominators already cleared. -/
inductive Charges : Nat → Nat → Prop
  | nil : Charges 0 0
  | cons (b k a u v w : Nat) (e : eligible b k) (p : u*(b-b/2) ≤ k*a)
      (rest : Charges v w) : Charges (a+v) (u+w)

theorem charges {s t : Nat} (h : Charges s t) : t ≤ 2*s := by
  induction h with
  | nil => decide
  | cons b k a u v w e p _ ih =>
    obtain ⟨hp,hk⟩ := multiplicity b k e
    have q := Nat.le_trans p (Nat.mul_le_mul_right a hk)
    have q' : u*(b-b/2) ≤ (2*a)*(b-b/2) := by
      rw [Nat.mul_assoc, Nat.mul_comm a (b-b/2), ← Nat.mul_assoc]
      exact q
    have hu := Nat.le_of_mul_le_mul_right q' hp
    omega

/-- All upper endpoints in units of 10^-12. m D > 0.039 * 0.24.
    Sample bound from the convolution inverse is at most twice the total. -/
theorem far_budget (main drift near tail samples cost : Nat)
    (hm : main ≤ 170000000) (hd : drift ≤ 12000000)
    (hn : near ≤ 30000000) (ht : tail ≤ 54000000)
    (hs : samples ≤ 2*(main+drift+near+tail)) (hc : Charges samples cost) :
    8*cost < 9360000000 := by
  have h := charges hc
  omega

theorem short_budget (e : Nat) (he : e ≤ 17000000) :
    8*e < 810000000 := by omega

/-- The sum of the two changes at equal and opposite displacements
    annihilates every affine test function. -/
theorem moments (a d k x y : Int) :
    (x*(k*a-d)+y) - 2*(x*(k*a)+y) + (x*(k*a+d)+y) = 0 := by
  rw [Int.mul_sub, Int.mul_add x (k*a) d]
  omega

/-- The defect after an eight-term correction is the ninth power. -/
theorem residual (r : Int) :
    (1+r)*(1-r+r^2-r^3+r^4-r^5+r^6-r^7+r^8) = 1+r^9 := by ipoly

theorem inverse_budget (p q : Nat) (hp : p ≤ 832548) (hq : q ≤ 38150) :
    q < 1000000 ∧ 1000000+p < 2*(1000000-q) := by omega

#print axioms interval
#print axioms multiplicity
#print axioms charges
#print axioms far_budget
#print axioms short_budget
#print axioms moments
#print axioms residual
#print axioms inverse_budget
end TP.EndpointA14
