import TwoPoint.Law

/- Finite flux and moment certificates. Edge values are cleared numerators.
   No enumeration of an infinite configuration is assumed. -/
namespace TP.FluxB1
variable {Ω E : Type} {μ : Law Ω}

-- Signed divergence, with east and north oriented positively.
def divZ (e n w s : Int) := e+n-w-s

theorem curl (a b c d : Int) : divZ (a-b) (c-a) (c-d) (d-b) = 0 := by
  unfold divZ
  omega

theorem gauge (e n w s a b c d : Int) :
    divZ (e+(a-b)) (n+(c-a)) (w+(c-d)) (s+(d-b)) = divZ e n w s := by
  unfold divZ
  omega

theorem forest (p k i j : Int) (h : k = 1+i+j) :
    p*k-p*i-p*j = p := by
  rw [h,Int.mul_add,Int.mul_add,Int.mul_one]
  omega

theorem lift (e n w s D a b c d : Int) :
    divZ (e-D*a) (n-D*b) (w-D*c) (s-D*d) =
      divZ e n w s - D * divZ a b c d := by
  unfold divZ
  simp only [Int.mul_sub,Int.mul_add]
  omega

theorem cell_join (p D n₁ n₂ k₁ k₂ u v edge : Int)
    (ha : u+edge = p*n₁-D*k₁) (hb : v-edge = p*n₂-D*k₂) :
    u+v = p*(n₁+n₂)-D*(k₁+k₂) := by
  rw [Int.mul_add,Int.mul_add]
  omega

theorem capacity {n k p D b a z : Int} (hd : 0 < D) (hn : 0 ≤ n)
    (ha : a ≤ p) (hc : a ≤ D-p) (h : z = p*n-D*k)
    (hz : -b ≤ z ∧ z ≤ b) (hs : b ≤ a*n) :
    0 ≤ k ∧ k ≤ n := by
  have u := Int.mul_le_mul_of_nonneg_right ha hn
  have v := Int.mul_le_mul_of_nonneg_right hc hn
  rw [Int.sub_mul] at v
  constructor
  · apply Int.le_of_mul_le_mul_left (a:=D)
    · rw [Int.mul_zero]; omega
    · exact hd
  · apply Int.le_of_mul_le_mul_left (a:=D)
    · omega
    · exact hd

def lin (l : List (E × Int)) (f : E → Int) : Int :=
  (l.map (fun r => r.2 * f r.1)).sum

def flow (l : List (E × Int)) (F : E → Ω → Int) (x : Ω) :=
  lin l (fun e => F e x)

def cov (μ : Law Ω) (f g : Ω → Int) := μ (fun x => f x * g x)

def dot [DecidableEq E] (a b : List (E × Int)) :=
  lin a (fun i => lin b (fun j => if i=j then 1 else 0))

theorem linear (hf : FiniteLaw μ) (l : List (E × Int)) (F : E → Ω → Int) :
    μ (flow l F) = lin l (fun i => μ (F i)) := by
  induction l with
  | nil => change μ (fun _ => 0) = 0; rw [hf.const,Int.zero_mul]
  | cons a l ih =>
    change μ (fun x => a.2 * F a.1 x + flow l F x) =
      a.2 * μ (F a.1) + lin l (fun i => μ (F i))
    rw [hf.plus,hf.mul,ih]

theorem zero_mean (hf : FiniteLaw μ) (l : List (E × Int)) (F : E → Ω → Int)
    (hz : ∀ i, μ (F i) = 0) : μ (flow l F) = 0 := by
  rw [linear hf]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.2 * μ (F a.1) + lin l (fun i => μ (F i)) = 0
    rw [hz,Int.mul_zero,ih,Int.zero_add]

theorem times (l : List (E × Int)) (F : E → Ω → Int) (g : Ω → Int) :
    (fun x => flow l F x * g x) = flow l (fun i x => F i x * g x) := by
  funext x
  induction l with
  | nil => exact Int.zero_mul _
  | cons a l ih =>
    change (a.2*F a.1 x + flow l F x)*g x =
      a.2*(F a.1 x*g x) + flow l (fun i y => F i y*g y) x
    rw [Int.add_mul,Int.mul_assoc,ih]

theorem bilinear (hf : FiniteLaw μ) (a b : List (E × Int)) (F : E → Ω → Int) :
    cov μ (flow a F) (flow b F) =
      lin a (fun i => lin b (fun j => cov μ (F i) (F j))) := by
  unfold cov
  rw [times,linear hf]
  have e (i : E) : μ (fun x => F i x*flow b F x) =
      lin b (fun j => μ (fun x => F i x*F j x)) := by
    simp only [Int.mul_comm (F i _), times,linear hf]
  simp only [e]

theorem scaling (l : List (E × Int)) (f : E → Int) (r : Int) :
    lin l (fun i => r*f i) = r*lin l f := by
  induction l with
  | nil => simp [lin]
  | cons a l ih =>
    change a.2*(r*f a.1)+lin l (fun i => r*f i) = r*(a.2*f a.1+lin l f)
    rw [ih,Int.mul_add,Int.mul_left_comm a.2 r]

theorem flux_covariance [DecidableEq E] (hf : FiniteLaw μ)
    (a b : List (E × Int)) (F : E → Ω → Int) (V : Int)
    (hv : ∀ i j, cov μ (F i) (F j) = V * (if i=j then 1 else 0)) :
    cov μ (flow a F) (flow b F) = V*dot a b := by
  rw [bilinear hf]
  simp only [hv, scaling, dot]

theorem cross_count (hf : FiniteLaw μ) (f g : Ω → Int)
    (p q : Int) (hc : μ f = 0) (hd : μ g = 0) :
    μ (fun x => (p-f x)*(q-g x)) = p*q*mass μ + cov μ f g := by
  have e (x : Ω) : (p-f x)*(q-g x) =
      p*q + (-p)*g x + (-q)*f x + f x*g x := by ipoly
  simp only [e,hf.plus,hf.const,hf.mul,hc,hd,Int.mul_zero,Int.add_zero,cov]

theorem fluctuation (n D p k : Int) :
    D*D*(k*(k-1)) - (p*p)*(n*(n-1)) =
      (D*k-p*n)*(D*k-p*n) + (p*n+p*n-D)*(D*k-p*n) - n*p*(D-p) := by
  ipoly

theorem uniform_pair (hf : FiniteLaw μ) (k : Ω → Int) (n D p : Int)
    (h : μ (fun x => D*k x-p*n) = 0) :
    D*D*μ (fun x => k x*(k x-1)) - (p*p)*(n*(n-1))*mass μ =
    μ (fun x => (D*k x-p*n)*(D*k x-p*n)) - n*p*(D-p)*mass μ := by
  have u := congrArg μ (funext (fun x => fluctuation n D p (k x)))
  simp only [Int.sub_eq_add_neg] at u h ⊢
  have neg (f : Ω → Int) : μ (fun x => -f x) = -μ f := by
    simpa only [Int.neg_mul,Int.one_mul] using hf.mul (-1) f
  simp only [hf.plus,neg,hf.const,hf.mul,h,Int.mul_zero,Int.add_zero,Int.neg_mul] at u h ⊢
  rw [h] at u
  simpa only [Int.mul_zero,Int.add_zero] using u

-- Pairwise independent finite masks: two distinct edges have private
-- independent masks. The other incident faces may be conditioned on.
def grid : Nat → Law Nat
  | 0 => fun _ => 0
  | n+1 => fun f => grid n f + f n

theorem grid_finite (n : Nat) : FiniteLaw (grid n) := by
  induction n with
  | zero =>
    have e : grid 0 = fun f => (0:Int) * f 0 := by funext f; simp [grid]
    rw [e]
    exact .scale 0 (by decide) (.atom _)
  | succ n ih => exact .add ih (.atom _)

theorem grid_mass (n : Nat) : mass (grid n) = (n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass (grid n) + 1 = _
    rw [ih]
    omega

def centered (D : Nat) (x : Nat) : Int := 2*(x:Int)+1-D

theorem grid_sum (n D : Nat) :
    grid n (centered D) = (n:Int)*((n:Int)-D) := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    change grid n (centered D) + centered D n = _
    rw [ih,centered,twice,Int.natCast_add,Int.natCast_one]
    ipoly

theorem mask_period (n : Nat) (f : Nat → Int) :
    grid n (fun i => f (i+1)) + f 0 = grid n f + f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grid]
    omega

theorem translated (n : Nat) (_hn : 0 < n) (a : Nat) (f : Nat → Int) :
    grid n (fun i => f ((i+a)%n)) = grid n f := by
  induction a with
  | zero =>
    have e (k : Nat) (h : k ≤ n) : grid k (fun i => f ((i+0)%n)) = grid k f := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [grid]
        change grid k (fun i => f ((i+0)%n)) + f ((k+0)%n) = grid k f + f k
        rw [ih (by omega), Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    exact e _ (by omega)
  | succ a ih =>
    have e := mask_period n (fun i => f ((i+a)%n))
    simp only [Nat.zero_add,Nat.add_mod_left,ih] at e
    have u : (fun i => f ((i+(a+1))%n)) = (fun i => f ((i+1+a)%n)) := by
      funext i
      rw [show i+(a+1) = i+1+a by omega]
    rw [u]
    omega

theorem mask_zero (n : Nat) (h : 0 < n) (a : Nat) :
    grid n (fun i => centered n ((i+a)%n)) = 0 := by
  rw [translated n h a (centered n),grid_sum,Int.sub_self,Int.mul_zero]

theorem private_masks (n : Nat) (h : 0 < n) (a b : Nat) :
    grid n (fun i => grid n (fun j =>
      centered n ((i+a)%n) * centered n ((j+b)%n))) = 0 := by
  have e (i : Nat) : grid n (fun j =>
      centered n ((i+a)%n) * centered n ((j+b)%n)) = 0 := by
    rw [(grid_finite n).mul,mask_zero n h b,Int.mul_zero]
  simp only [e,(grid_finite n).const,Int.zero_mul]

theorem grid_variance (n D : Nat) :
    3*grid n (fun i => centered D i * centered D i) =
      (n:Int)*((n:Int)*(n:Int)-1+3*(((n:Int)-D)*((n:Int)-D))) := by
  have triple (x : Int) : 3*x = x+x+x := by omega
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [grid, Int.mul_add, ih]
    simp only [centered,twice,triple,Int.natCast_add,Int.natCast_one]
    ipoly

theorem mask_variance (n : Nat) (h : 0 < n) (a : Nat) :
    3*grid n (fun i => centered n ((i+a)%n) * centered n ((i+a)%n)) =
       (n:Int)*((n:Int)*(n:Int)-1) := by
  rw [translated n h a (fun i => centered n i * centered n i),grid_variance]
  simp

theorem residual_energy {x y s : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x ≤ s) (ht : y ≤ s) :
    (x-y)*(x-y) ≤ s*s := by
  have a := Int.mul_nonneg (show 0 ≤ s-(x-y) by omega) (show 0 ≤ s+(x-y) by omega)
  ipoly

theorem pool {b r t a : Int} (h : 4*b ≤ a*r) (k : 4*t ≤ a*r) :
    4*b+4*t ≤ 2*a*r := by
  rw [Int.mul_assoc 2]
  omega

theorem correction_variance (hf : FiniteLaw μ) (s z : Ω → Int)
    (ho : cov μ s z = 0) :
    μ (fun i => (s i-z i)*(s i-z i)) =
      μ (fun i => s i*s i) + μ (fun i => z i*z i) := by
  have e (i : Ω) : (s i-z i)*(s i-z i) =
      (s i*s i+z i*z i) + (-2)*(s i*z i) := by
    rw [Int.neg_mul,twice]
    ipoly
  unfold cov at ho
  simp only [e,hf.plus,hf.mul,ho,Int.mul_zero,Int.add_zero]

theorem without_replacement {n k : Int} (hk : 0 ≤ k) (h : k ≤ n) :
    n*(k*(k-1)) ≤ (n-1)*(k*k) := by
  have u := Int.mul_nonneg hk (show 0 ≤ n-k by omega)
  ipoly

theorem weight_loss {N w : Int} (hn : w ≤ N) :
    N*N-w*w+w*(N-w) ≤ 3*N*(N-w) := by
  have u := Int.mul_nonneg (show 0 ≤ N-w by omega) (show 0 ≤ N-w by omega)
  have e : 3*N=N+N+N := by omega
  rw [e]
  ipoly

theorem counts_across [DecidableEq E] (hf : FiniteLaw μ)
    (a b : List (E × Int)) (F : E → Ω → Int) (V p q : Int)
    (hz : ∀ i, μ (F i) = 0)
    (hv : ∀ i j, cov μ (F i) (F j) = V * (if i=j then 1 else 0)) :
    μ (fun x => (p-flow a F x)*(q-flow b F x)) =
      p*q*mass μ + V*dot a b := by
  rw [cross_count hf _ _ _ _ (zero_mean hf a F hz) (zero_mean hf b F hz),
    flux_covariance hf a b F V hv]

theorem inside_count [DecidableEq E] (hf : FiniteLaw μ)
    (a : List (E × Int)) (F : E → Ω → Int) (V n D p : Int)
    (hz : ∀ i, μ (F i) = 0)
    (hv : ∀ i j, cov μ (F i) (F j) = V * (if i=j then 1 else 0))
    (k : Ω → Int) (h : ∀ x, D*k x = p*n-flow a F x) :
    D*D*μ (fun x => k x*(k x-1)) - (p*p)*(n*(n-1))*mass μ =
      V*dot a a - n*p*(D-p)*mass μ := by
  have e (x : Ω) : D*k x-p*n = (-1)*flow a F x := by rw [h]; omega
  have u : μ (fun x => D*k x-p*n) = 0 := by
    simp only [e,hf.mul,zero_mean hf a F hz,Int.mul_zero]
  rw [uniform_pair hf _ _ _ _ u]
  have eq (x : Ω) : (D*k x-p*n)*(D*k x-p*n) = flow a F x*flow a F x := by
    rw [e,Int.neg_mul,Int.one_mul,Int.neg_mul_neg]
  simp only [eq]
  rw [← flux_covariance hf a a F V hv]
  rfl

end TP.FluxB1
