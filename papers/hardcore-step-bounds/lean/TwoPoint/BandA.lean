import TwoPoint.OrderA

/-! Finitely many statistics of the process and its first ten successors.
The input law uses unnormalized integer weights. -/
namespace TP.BandA
open OrderA
set_option maxHeartbeats 2500000

structure Row where
  origin : Bool
  z : Nat → Dir
  inside : Nat → Nat
  edge : Nat → Bool

def act (x : Row) := bit x.origin
def left (k : Nat) (x : Row) := x.inside k + x.origin.toNat
def right (k : Nat) (x : Row) := x.inside k + (x.edge k).toNat
def a (k : Nat) (x : Row) := act x * acc x.z k
def b (k : Nat) (x : Row) := act x * acc x.z (x.inside k)
def dotAt (i j : Nat) (x : Row) := act x * dot (x.z i) (x.z j)
def err (k : Nat) (x : Row) := hi k (left k x) + lo k (right k x)
def good (x : Row) := ∀ k, 1 ≤ k → k ≤ 10 → x.origin = true → x.edge k = true →
    acc x.z (x.inside k+1) = acc x.z (x.inside k)

theorem point (x : Row) (h : good x) (k : Nat) (hk : 1 ≤ k) (hK : k ≤ 10) :
    -err k x ≤ a k x - b k x ∧ a k x - b k x ≤ err k x := by
  cases e : x.origin with
  | false =>
    have he : 0 ≤ err k x := by
      unfold err hi lo
      split <;> split <;> omega
    simp only [a,b,act,e,show bit false = 0 by rfl,Int.zero_mul]
    omega
  | true =>
    simp only [a,b,err,act,left,right,e,show bit true = 1 by rfl,
      Int.one_mul,Bool.toNat_true]
    exact prefix_error x.z k (x.inside k) (x.edge k) (h k hk hK e)

abbrev Obs := {x : Row // good x}
variable {μ : Law Obs}

def massAt (μ : Law Obs) := μ (fun x => act x.val)
def A (μ : Law Obs) (k : Nat) := μ (fun x => a k x.val)
def B (μ : Law Obs) (k : Nat) := μ (fun x => b k x.val)
def Q (μ : Law Obs) (k : Nat) := μ (fun x => q k (left k x.val))
def D (μ : Law Obs) (i j : Nat) := μ (fun x => dotAt i j x.val)

def balance (μ : Law Obs) := ∀ k, 1 ≤ k → k ≤ 10 →
    μ (fun x => lo k (right k x.val)) = μ (fun x => lo k (left k x.val))
def invariant (μ : Law Obs) := ∀ i j, i < j → j ≤ 10 → D μ i j = D μ 0 (j-i)

theorem compare (hm : FiniteLaw μ) (h : balance μ)
    (k : Nat) (hk : 1 ≤ k) (hK : k ≤ 10) :
    -Q μ k ≤ 2*(A μ k - B μ k) ∧ 2*(A μ k - B μ k) ≤ Q μ k := by
  let E (x : Obs) := err k x.val
  let G (x : Obs) := a k x.val + (-1)*b k x.val
  have ge : μ G = A μ k - B μ k := by
    unfold G A B
    rw [hm.plus, hm.mul]; omega
  have le := hm.mono (fun x => (-1)*E x) G (fun x => by
    have u := point x.val x.property k hk hK
    dsimp only [E,G]
    omega)
  have ri := hm.mono G E (fun x => by
    have u := point x.val x.property k hk hK
    dsimp only [E,G]
    omega)
  rw [hm.mul,ge] at le
  rw [ge] at ri
  have up := hm.mono (fun x => 2*(hi k (left k x.val)+lo k (left k x.val)))
    (fun x => q k (left k x.val)) (fun x => residual _ _)
  rw [hm.mul,hm.plus,← h k hk hK, ← hm.plus] at up
  change 2 * μ E ≤ Q μ k at up
  omega

theorem below (hm : FiniteLaw μ) (z : Obs → Int)
    (h : ∀ x, 0 ≤ z x) : 0 ≤ μ z := by
  have t := hm.mono (fun _ => 0) z h
  rwa [hm.const,Int.zero_mul] at t

theorem total (hm : FiniteLaw μ) (f : Obs → Nat → Int) (k : Nat) :
    μ (fun x => tot (f x) k) = tot (fun i => μ (fun x => f x i)) k := by
  induction k with
  | zero => simp only [tot,hm.const,Int.zero_mul]
  | succ k ih => simp only [tot,hm.plus,ih]

theorem scale (v : Int) (f : Nat → Int) (k : Nat) :
    v * tot f k = tot (fun i => v * f i) k := by
  induction k with
  | zero => simp [tot]
  | succ k ih => simp only [tot,Int.mul_add,ih]

theorem restrict (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    tot f n = tot g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [tot]
    rw [h k (by omega), ih (fun i hi => h i (by omega))]

def cumul (d : Nat → Int) (k : Nat) := tot (fun i => sign (i+1) * d (i+1)) k
def triangular (d : Nat → Int) := tot (fun j => tot (fun i => d (j-i)) j) 11

theorem cumul_eq (hm : FiniteLaw μ) (k : Nat) :
    A μ k = cumul (D μ 0) k := by
  unfold A a acc cumul D dotAt
  simp only [scale]
  rw [total hm (fun x i => act x.val * (sign (i+1)*dot (x.val.z 0) (x.val.z (i+1))))]
  simp only [Int.mul_left_comm (act _) (sign _),hm.mul]

theorem gram (hm : FiniteLaw μ) (hi : invariant μ) :
    0 ≤ 10*massAt μ + 2*triangular (D μ 0) := by
  have u := below hm (fun x => act x.val * (10 + 2*tot (pairs x.val.z) 11))
    (fun x => Int.mul_nonneg (by unfold act bit; split <;> decide) (eleven _))
  have eq (x : Obs) : act x.val * (10 + 2*tot (pairs x.val.z) 11) =
      10*act x.val + 2*tot (fun j => tot (fun i => dotAt i j x.val) j) 11 := by
    rw [Int.mul_add,Int.mul_comm (act _) 10,Int.mul_left_comm (act _) 2]
    simp only [scale,pairs,dotAt]
  simp only [eq,hm.plus,hm.mul] at u
  rw [total hm (fun x j => tot (fun i => dotAt i j x.val) j)] at u
  have t (j : Nat) : μ (fun x => tot (fun i => dotAt i j x.val) j) =
      tot (fun i => D μ i j) j :=
    total hm (fun x i => dotAt i j x.val) j
  simp only [t] at u
  have v : triangular (D μ 0) = tot (fun j => tot (fun i => D μ i j) j) 11 := by
    apply restrict
    intro j hj
    apply restrict
    intro i h
    exact (hi i j h (by omega)).symm
  rw [v]
  exact u

def combine (A : Nat → Int) := (-19)*A 1 + (17)*A 2 + (-15)*A 3 + (13)*A 4 + (-11)*A 5 + (9)*A 6 + (-7)*A 7 + (5)*A 8 + (-3)*A 9 + (1)*A 10

theorem telescoping (d : Nat → Int) :
    triangular d = combine (cumul d) := by
  simp [triangular,combine,cumul,tot,sign]
  omega

theorem signed (hm : FiniteLaw μ) (hi : invariant μ) :
    0 ≤ 10*massAt μ + 2*combine (A μ) := by
  rw [show A μ = cumul (D μ 0) from funext (cumul_eq hm),← telescoping]
  exact gram hm hi

def cost (t : Nat → Int) := 19*t 1 + 17*t 2 + 15*t 3 + 13*t 4 + 11*t 5 + 9*t 6 + 7*t 7 + 5*t 8 + 3*t 9 + 1*t 10

theorem separation (hm : FiniteLaw μ) (h : balance μ) (hi : invariant μ) :
    0 ≤ 10 * massAt μ + 2*combine (B μ) + cost (Q μ) := by
  have h0 := signed hm hi
  have t1 := (compare hm h 1 (by decide) (by decide)).1
  have t2 := (compare hm h 2 (by decide) (by decide)).2
  have t3 := (compare hm h 3 (by decide) (by decide)).1
  have t4 := (compare hm h 4 (by decide) (by decide)).2
  have t5 := (compare hm h 5 (by decide) (by decide)).1
  have t6 := (compare hm h 6 (by decide) (by decide)).2
  have t7 := (compare hm h 7 (by decide) (by decide)).1
  have t8 := (compare hm h 8 (by decide) (by decide)).2
  have t9 := (compare hm h 9 (by decide) (by decide)).1
  have t10 := (compare hm h 10 (by decide) (by decide)).2
  unfold combine at h0 ⊢
  unfold cost
  omega

def factor (k : Nat) (a b : Int) := (k:Int)*a+(k:Int)*k*b

theorem sum_cost (a b : Int) :
    cost (fun k => factor k a b) = 385*a + 2035*b := by
  simp [factor,cost]
  omega

def oddMass (k : Nat) (a : Int) := if k%2=1 then a else 0

theorem sum_band (a : Int) : combine (fun k => oddMass k a) = -55*a := by
  simp [oddMass,combine]
  omega

theorem scaled (hm : FiniteLaw μ) (h : balance μ) (hi : invariant μ)
    {t u v s z : Int} (ht : 0 < t) (ha : t * massAt μ = u)
    (hb : ∀ k, 1 ≤ k → k ≤ 10 → t*B μ k = oddMass k v)
    (hq : ∀ k, 1 ≤ k → k ≤ 10 → t*Q μ k = factor k s z) :
    0 ≤ 10*u - 110*v + 385*s + 2035*z := by
  have ie := Int.mul_nonneg (Int.le_of_lt ht) (separation hm h hi)
  have eb : t * combine (B μ) = -55*v := by
    rw [← sum_band v]
    unfold combine
    simp only [Int.mul_add]
    have commute (i w : Int) : t*(i*w) = i*(t*w) := Int.mul_left_comm _ _ _
    rw [commute (-19) (B μ 1),hb 1 (by decide) (by decide)]
    rw [commute (17) (B μ 2),hb 2 (by decide) (by decide)]
    rw [commute (-15) (B μ 3),hb 3 (by decide) (by decide)]
    rw [commute (13) (B μ 4),hb 4 (by decide) (by decide)]
    rw [commute (-11) (B μ 5),hb 5 (by decide) (by decide)]
    rw [commute (9) (B μ 6),hb 6 (by decide) (by decide)]
    rw [commute (-7) (B μ 7),hb 7 (by decide) (by decide)]
    rw [commute (5) (B μ 8),hb 8 (by decide) (by decide)]
    rw [commute (-3) (B μ 9),hb 9 (by decide) (by decide)]
    rw [commute (1) (B μ 10),hb 10 (by decide) (by decide)]
  have eq : t * cost (Q μ) = 385*s + 2035*z := by
    rw [← sum_cost s z]
    unfold cost
    simp only [Int.mul_add]
    have commute (i w : Int) : t*(i*w) = i*(t*w) := Int.mul_left_comm _ _ _
    rw [commute 19 (Q μ 1),hq 1 (by decide) (by decide)]
    rw [commute 17 (Q μ 2),hq 2 (by decide) (by decide)]
    rw [commute 15 (Q μ 3),hq 3 (by decide) (by decide)]
    rw [commute 13 (Q μ 4),hq 4 (by decide) (by decide)]
    rw [commute 11 (Q μ 5),hq 5 (by decide) (by decide)]
    rw [commute 9 (Q μ 6),hq 6 (by decide) (by decide)]
    rw [commute 7 (Q μ 7),hq 7 (by decide) (by decide)]
    rw [commute 5 (Q μ 8),hq 8 (by decide) (by decide)]
    rw [commute 3 (Q μ 9),hq 9 (by decide) (by decide)]
    rw [commute 1 (Q μ 10),hq 10 (by decide) (by decide)]
  rw [Int.mul_add, Int.mul_add, Int.mul_left_comm t 10, ha, Int.mul_left_comm t 2,eb,eq] at ie
  omega

end TP.BandA
