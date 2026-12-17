import TwoPoint.Law

/-! Finite algebra for the shot-noise obstruction.
Pair energy uses ordered pairs. I and L are scaled intensity and log marks.
The file does not assume a formalization of continuum point processes. -/
namespace TP.GibbsEnergy

variable {X Y : Type} {m : Law X} {n : Law Y} {A B D : Int}

def double (m : Law X) (f : X → X → Int) := m (fun x => m (f x))
def cost (u : Y → Y → Int) (s : Nat → Y) : Nat → Int
  | 0 => 0
  | k+1 => cost u s k + rows u s k k
where
  rows (u : Y → Y → Int) (s : Nat → Y) (k : Nat) : Nat → Int
    | 0 => 0
    | j+1 => rows u s k j + (u (s k) (s j) + u (s j) (s k))

def Stable (u : Y → Y → Int) (B : Int) :=
  ∀ (s : Nat → Y) (k : Nat), -(B * k) ≤ cost u s k

def Common (m : Law X) (u : Y → Y → Int) (s : X → Nat → Y) (k : Nat) (A : Int) :=
  ∀ i j, i < k → j < k → i ≠ j → m (fun x => u (s x i) (s x j)) = A

theorem rows {u : Y → Y → Int} {s : X → Nat → Y} {k : Nat}
    (hm : FiniteLaw m) (ha : Common m u s k A) (i j : Nat) (hi : i < k) (hj : j ≤ i) :
    m (fun x => cost.rows u (s x) i j) = (j:Int) * (2*A) := by
  induction j with
  | zero => simp [cost.rows,hm.const]
  | succ j ih =>
    simp only [cost.rows,hm.plus,ih (by omega),ha i j hi (by omega) (by omega),
      ha j i (by omega) hi (by omega),Int.natCast_add, Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem energy {u : Y → Y → Int} {s : X → Nat → Y} {k : Nat}
    (hm : FiniteLaw m) (ha : Common m u s k A) (j : Nat) (hj : j ≤ k) :
    m (fun x => cost u (s x) j) = (j:Int)*(j-1:Int)*A := by
  induction j with
  | zero => simp [cost,hm.const]
  | succ j ih =>
    rw [show (fun x => cost u (s x) (j+1)) = (fun x =>
        cost u (s x) j + cost.rows u (s x) j j) by rfl,hm.plus,ih (by omega),
      rows hm ha j j (by omega) (by omega)]
    simp only [Int.natCast_add, Int.natCast_one, Int.add_sub_cancel]
    rw [twice A]
    ipoly

theorem stable_test {u : Y → Y → Int} {s : X → Nat → Y} {k : Nat}
    (hm : FiniteLaw m) (ha : Common m u s k A) (hs : Stable u B) (hk : 0 < k) :
    -(B * mass m) ≤ (k-1:Int)*A := by
  have h := hm.mono (fun _ => -(B*(k:Int))) (fun x => cost u (s x) k)
    (fun x => hs _ _)
  rw [hm.const,energy hm ha k (by omega)] at h
  apply Int.le_of_mul_le_mul_left _ (show 0 < (k:Int) by omega)
  simpa only [Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h

theorem nonnegative (A B D : Int) (_hd : 0 < D)
    (h : ∀ k : Nat, -(B*D) ≤ (k:Int)*A) : 0 ≤ A := by
  by_cases e : 0 ≤ A
  · exact e
  have h1 := h ((B*D).natAbs+1)
  have h2 := Int.mul_le_mul_of_nonneg_left (show A ≤ -1 by omega)
    (show (0:Int) ≤ ↑((B*D).natAbs+1 : Nat) by omega)
  rw [Int.mul_neg, Int.mul_one] at h2
  omega

/-- A rational version with possibly different sample spaces at each k.
D is the *fixed* denominator of the common averaged pair energy A/D. -/
theorem stable_average {u : Y → Y → Int}
    (hd : 0 < D) (hs : Stable u B)
    (samples : ∀ k : Nat, ∃ (m : Law X) (s : X → Nat → Y) (q : Int),
      FiniteLaw m ∧ 0 < mass m ∧ Common m u s (k+1) q ∧ D*q = mass m*A) :
    0 ≤ A := by
  apply nonnegative A B D hd
  intro k
  obtain ⟨v,s,q,hv,hp,ha,he⟩ := samples k
  have t := stable_test hv ha hs (by omega)
  rw [show ((↑(k+1):Int)-1) = k by omega] at t
  have t' := Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt hd)
  rw [Int.mul_left_comm D _ q,he] at t'
  apply Int.le_of_mul_le_mul_left _ hp
  simpa only [Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using t'

def oscill (I L : X → Int) (x y : X) := (I x-I y)*(L x-L y)
def cov (m : Law X) (I L : X → Int) :=
  mass m * m (fun x => I x*L x) - m I*m L

theorem twice_cov (hm : FiniteLaw m) (I L : X → Int) :
    double m (oscill I L) = 2*cov m I L := by
  let g := fun x => I x * L x
  have e (x y : X) : oscill I L x y =
      g x + ((-I x)*L y) + ((-L x)*I y) + g y := by
    unfold oscill g
    ipoly
  have h (x : X) :
      m (oscill I L x) =
      mass m * g x + (-(m L))*I x + (-(m I))*L x + m g := by
    rw [funext (e x),hm.plus,hm.plus,hm.plus,hm.const,hm.mul,hm.mul]
    simp only [Int.neg_mul,Int.mul_neg,Int.mul_comm]
  unfold double cov
  simp only [h,hm.plus,hm.mul,hm.const]
  unfold g
  rw [twice]
  ipoly

/-- A strict integrated log-monotonicity and a nonpositive
energy covariance cannot hold simultaneously. -/
theorem obstruction (hm : FiniteLaw m) (I L : X → Int)
    (positive : 0 < double m (oscill I L))
    (hA : 0 ≤ A) (hd : 0 < D) (relation : D*cov m I L = -A) : False := by
  rw [twice_cov hm] at positive
  have t := Int.mul_pos hd (show 0 < cov m I L by omega)
  omega

theorem gnz_contradiction {u : Y → Y → Int} (hm : FiniteLaw m) (I L : X → Int)
    (positive : 0 < double m (oscill I L)) (hd : 0 < D)
    (relation : D * cov m I L = -A)
    (hs : Stable u B)
    (samples : ∀ k : Nat, ∃ (v : Law X) (s : X → Nat → Y) (q : Int),
      FiniteLaw v ∧ 0 < mass v ∧ Common v u s (k+1) q ∧ D*q = mass v*A) : False :=
  obstruction hm I L positive (stable_average hd hs samples) hd relation

end TP.GibbsEnergy
