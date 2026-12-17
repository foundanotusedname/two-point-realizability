import TwoPoint.Law

/-! Ordered occupied sites in the width 1/3 discretisation.
In an occupied row, z i encodes (-1)^i times the fourth root associated
with the position of the i-th successor, counting the origin as zero. -/
namespace TP.OrderA

inductive Dir where | e | n | w | s
def re : Dir → Int | .e => 1 | .w => -1 | _ => 0
def im : Dir → Int | .n => 1 | .s => -1 | _ => 0
def dot (x y : Dir) := re x * re y + im x * im y

theorem unit (x : Dir) : re x * re x + im x * im x = 1 := by
  cases x <;> decide

theorem limit (x y : Dir) : -1 ≤ dot x y ∧ dot x y ≤ 1 := by
  cases x <;> cases y <;> decide

def tot (x : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => tot x k + x k

theorem odd_step (z : Nat → Dir) (k : Nat) :
    (tot (fun i => re (z i)) k + tot (fun i => im (z i)) k - (k:Int)) % 2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tot]
    cases z k <;> simp only [re,im] at ih ⊢ <;> omega

def pairs (z : Nat → Dir) (j : Nat) := tot (fun i => dot (z i) (z j)) j

theorem bilinear (z : Nat → Dir) (y : Dir) (k : Nat) :
    tot (fun i => dot (z i) y) k =
    tot (fun i => re (z i)) k * re y + tot (fun i => im (z i)) k * im y := by
  induction k with
  | zero => simp [tot]
  | succ k ih =>
    simp only [tot,ih,Int.add_mul]
    unfold dot
    omega

theorem norm (z : Nat → Dir) (k : Nat) :
    let a := tot (fun i => re (z i)) k
    let b := tot (fun i => im (z i)) k
    a*a+b*b = (k : Int) + 2*tot (pairs z) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := unit (z k)
    simp only [tot,Int.natCast_add,Int.natCast_one] at ih ⊢
    simp only [pairs, bilinear] at ih ⊢
    ipoly

theorem eleven (z : Nat → Dir) : 0 ≤ 10 + 2*tot (pairs z) 11 := by
  let a := tot (fun i => re (z i)) 11
  let b := tot (fun i => im (z i)) 11
  have h : (a+b-11)%2 = 0 := odd_step z 11
  have u : a*a+b*b = 11 + 2*tot (pairs z) 11 := norm z 11
  have sq (v : Int) : 0 ≤ v*v ∧ (v*v = 0 → v = 0) :=
    by
      constructor
      · by_cases hv : 0 ≤ v
        · exact Int.mul_nonneg hv hv
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · intro e
        rcases Int.mul_eq_zero.mp e with e|e <;> exact e
  have ha := sq a
  have hb := sq b
  omega

def sign (k : Nat) : Int := if k%2=0 then 1 else -1

def acc (z : Nat → Dir) (k : Nat) :=
  tot (fun i => sign (i+1)*dot (z 0) (z (i+1))) k

theorem lipschitz (z : Nat → Dir) (a b : Nat) (h : a ≤ b) :
    (a:Int)-b ≤ acc z b - acc z a ∧ acc z b - acc z a ≤ (b:Int)-a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    by_cases e : a = b+1
    · subst a; omega
    have j := ih (by omega)
    have t := limit (z 0) (z (b+1))
    have eq : acc z (b+1) = acc z b + sign (b+1)*dot (z 0) (z (b+1)) := rfl
    rw [eq,sign]
    split <;> simp only [Int.neg_mul,Int.one_mul] <;> omega

def hi (k n : Nat) : Int := if (k:Int)+1 < n then (n:Int)-k-1 else 0
def lo (k n : Nat) : Int := if n < k then (k:Int)-n else 0
def q (k n : Nat) : Int := ((n:Int)-k)*((n:Int)-k-1)

theorem residual (k n : Nat) : 2*(hi k n+lo k n) ≤ q k n := by
  let v := (n:Int)-k
  have prod (r : Int) : 0 ≤ r*(r-1) := by
    by_cases e : 0 < r
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have a := prod (v-1)
  have b := prod (v+1)
  have c := prod v
  unfold v at a b c
  unfold hi lo q
  split <;> split <;> ipoly

theorem prefix_error (z : Nat → Dir) (k t : Nat) (b : Bool) :
    let cost := hi k (t+1) + lo k (t+b.toNat)
    (b = true → acc z (t+1) = acc z t) →
    -cost ≤ acc z k - acc z t ∧ acc z k - acc z t ≤ cost := by
  dsimp only
  intro h
  have e := lipschitz z
  by_cases u : k ≤ t
  · have w := e k t u
    unfold hi lo
    split <;> split <;> omega
  · cases b with
    | false =>
      have w := e t k (by omega)
      simp only [Bool.toNat_false, Nat.add_zero]
      unfold hi lo
      split <;> split <;> omega
    | true =>
      have w := e (t+1) k (by omega)
      have r := h rfl
      simp only [Bool.toNat_true]
      unfold hi lo
      split <;> split <;> omega

end TP.OrderA
