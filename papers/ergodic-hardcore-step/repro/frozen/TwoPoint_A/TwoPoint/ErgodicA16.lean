import Std

namespace TP.ErgodicA16

/-- Circulation of a vertex difference leaves the divergence
    of a hexagonal cell unchanged, even before taking expectations. -/
theorem hexagon (a b c d e f u v w x y z : Int) :
    (a+v-u)+(b+w-v)+(c+x-w)+(d+y-x)+(e+z-y)+(f+u-z) =
    a+b+c+d+e+f := by omega

/-- (S3) counts from a bounded integral flow. -/
theorem count_bound (a b c d e f n L : Int)
    (ha : -5*L ≤ a ∧ a ≤ 5*L) (hb : -5*L ≤ b ∧ b ≤ 5*L)
    (hc : -5*L ≤ c ∧ c ≤ 5*L) (hd : -5*L ≤ d ∧ d ≤ 5*L)
    (he : -5*L ≤ e ∧ e ≤ 5*L) (hf : -5*L ≤ f ∧ f ≤ 5*L) :
    n-30*L ≤ n+(a+b+c+d+e+f) ∧ n+(a+b+c+d+e+f) ≤ n+30*L := by omega

/-- The two-neighbor union bound. On good configurations at least
    a third of priority permutations give the cell both strips.
    All masses have a common denominator. -/
theorem corner (total badA badB good keep : Nat) (ht : 0 < total)
    (ha : 500*badA ≤ total) (hb : 500*badB ≤ total)
    (hu : total ≤ good+badA+badB) (hp : good ≤ 3*keep) :
    250*keep ≥ 83*total ∧ 100*total < 314*keep := by omega

/-- At integer scale s, rounding the residue u to a bit with
    weights u and s-u centers the error. -/
theorem centered (s u : Int) :
    u*(s-u) + (s-u)*(-u) = 0 := by
  rw [Int.mul_neg, Int.mul_comm (s-u) u]
  omega

/-- For a list of oriented boundary contributions, reversing all edges
    cancels all internal contributions in the sum over both sides. -/
def ledger : List Int → Int
  | [] => 0
  | a :: t => a + ledger t

theorem internal_cancel (l : List Int) :
    ledger l + ledger (l.map (fun x => -x)) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [ledger, List.map_cons]
    omega

/-- Exact affine cancellation (E3) after clearing the denominator
    of a two-component mixture, pointwise on any scalar test. -/
theorem restore (p q target defect fixval : Int)
    (h : p*(fixval-target) = -((q-p)*defect)) :
    (q-p)*(target+defect) + p*fixval = q*target := by
  rw [Int.mul_sub] at h
  rw [Int.mul_add, Int.sub_mul q p target]
  omega

#print axioms hexagon
#print axioms count_bound
#print axioms corner
#print axioms centered
#print axioms internal_cancel
#print axioms restore
end TP.ErgodicA16
