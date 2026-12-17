import Std

/-! Exact finite arithmetic used in the planar endpoint construction.
All expectations below use unnormalised integer masses. -/
namespace EndpointB2

def trial (a b : Int) (f : Int → Int) := b * f (-a) + a * f b
def sq (x : Int) := x*x

theorem trial_mass (a b : Int) : trial a b (fun _ => 1) = a+b := by
  simp [trial,Int.add_comm]

theorem trial_mean (a b : Int) : trial a b id = 0 := by
  simp only [trial,id,Int.mul_neg,Int.mul_comm b a]
  omega

theorem trial_second (a b : Int) : trial a b sq = (a+b)*(a*b) := by
  simp only [trial,sq,Int.neg_mul_neg,Int.add_mul]
  congr 1 <;> ac_rfl

/-- The first pair of possible errors is -a,b, the second -c,d.
After division by the denominator these are integer rounding errors. -/
def mix (a b c d v : Int) (f : Int → Int) :=
  ((c*d-v)*(c+d))*trial a b f + ((v-a*b)*(a+b))*trial c d f

theorem nonneg (a b c d v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (lo : a*b ≤ v) (hi : v ≤ c*d)
    (f : Int → Int) (hf : ∀ z, 0 ≤ f z) : 0 ≤ mix a b c d v f := by
  apply Int.add_nonneg
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      (Int.add_nonneg (Int.mul_nonneg hb (hf _)) (Int.mul_nonneg ha (hf _)))
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      (Int.add_nonneg (Int.mul_nonneg hd (hf _)) (Int.mul_nonneg hc (hf _)))

theorem mass (a b c d v : Int) :
    mix a b c d v (fun _ => 1) = (c*d-a*b)*((a+b)*(c+d)) := by
  rw [mix,trial_mass,trial_mass,Int.mul_assoc, Int.mul_comm (c+d) (a+b),
    Int.mul_assoc (v-a*b),← Int.add_mul]
  rw [show c*d-v+(v-a*b)=c*d-a*b by omega]

theorem positive (a b c d v : Int) (h : a*b < c*d)
    (h₁ : 0 < a+b) (h₂ : 0 < c+d) :
    0 < mix a b c d v (fun _ => 1) := by
  rw [mass]
  exact Int.mul_pos (by omega) (Int.mul_pos h₁ h₂)

theorem unbiased (a b c d v : Int) : mix a b c d v id = 0 := by
  simp [mix,trial_mean]

theorem variance (a b c d v : Int) :
    mix a b c d v sq = mix a b c d v (fun _ => 1)*v := by
  rw [mass,mix,trial_second,trial_second]
  have u : (c*d-v)*(a*b)+(v-a*b)*(c*d)=(c*d-a*b)*v := by
    rw [Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.mul_comm (a*b),Int.mul_comm v (a*b),
      Int.mul_comm v (c*d)]
    omega
  calc
    _ = ((c*d-v)*(a*b)+(v-a*b)*(c*d))*((a+b)*(c+d)) := by
      rw [Int.add_mul ((c*d-v)*(a*b))]
      congr 1 <;> ac_rfl
    _ = _ := by rw [u]; ac_rfl

theorem grid (a D m : Int) :
    a + (-a) = 0*D ∧ a + (D-a) = 1*D ∧
    a + (-(a+m*D)) = (-m)*D ∧ a + (D-a+m*D) = (1+m)*D := by
  rw [Int.add_mul,Int.neg_mul,Int.zero_mul,Int.one_mul]
  omega

/-- Marginal probability n/N for the representative of a child,
followed by losing the contest for the parent with probability (P-N)/P. -/
theorem dropped (n N P : Int) :
    (n * (P-N)) * (N*P) = (N*P) * (P-N) * n := by ac_rfl

theorem telescope (a b c : Int) : (a*b)*(b*c) = (b*b)*(a*c) := by ac_rfl

/-- Four colour product with independently compensated marginals. -/
theorem product (a b c d u v w z A B C D : Int)
    (h₁ : a*u=A) (h₂ : b*v=B) (h₃ : c*w=C) (h₄ : d*z=D) :
    (a*b*c*d)*(u*v*w*z)=A*B*C*D := by
  rw [← h₁,← h₂,← h₃,← h₄]
  ac_rfl

/-- Conditional sum over the choice of a triangle. -/
def total : List (Int × Int) → Int
  | [] => 0
  | (w,g)::l => w*g+total l

def norm : List (Int × Int) → Int
  | [] => 0
  | (w,_)::l => w+norm l

def weighted (s : Int) : List (Int × Int) → Int
  | [] => 0
  | (w,g)::l => w*(s*g)+weighted s l

theorem compose (s : Int) (l : List (Int × Int)) : weighted s l = s * total l := by
  induction l with
  | nil => simp [weighted,total]
  | cons a l h =>
    rcases a with ⟨w,g⟩
    rw [weighted,total,h,Int.mul_add,Int.mul_left_comm w]

theorem calibrate (l : List (Int × Int)) (hp : 0 < norm l) :
    0 < norm l ∧ weighted (norm l) l = norm l * total l := ⟨hp,compose _ _⟩

/-- Scalar barycentric inertia formula with the distinguished point at 0. -/
theorem inertia (a b c x y z : Int) :
    (a+b+c)*(a*sq x+b*sq y+c*sq z) -
      (a*b*sq (x-y)+a*c*sq (x-z)+b*c*sq (y-z)) =
    sq (a*x+b*y+c*z) := by
  simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_assoc,Int.mul_left_comm]
  omega

def dist (x y : Int) := sq x + sq y

theorem balance (a b c x y z X Y Z : Int)
    (h : a*x+b*y+c*z=0) (k : a*X+b*Y+c*Z=0) :
    (a+b+c)*(a*dist x X+b*dist y Y+c*dist z Z) =
      a*b*dist (x-y) (X-Y)+a*c*dist (x-z) (X-Z)+b*c*dist (y-z) (Y-Z) := by
  have t := inertia a b c x y z
  have u := inertia a b c X Y Z
  rw [h,show sq 0 = 0 by decide] at t
  rw [k,show sq 0 = 0 by decide] at u
  simp only [dist,Int.mul_add] at t u ⊢
  omega

theorem cutoff (inner outer i o : Int) (eq : inner = outer)
    (hi : 0 ≤ i) (ho : o ≤ outer) (sep : o = 0 ∨ i = inner) :
    o-i ≤ 0 ∧ (i = inner → o = outer → o-i = 0) := by omega

theorem count_pair (n D p q : Int) :
    (p*p*n*n+q-p*n*D) - p*p*n*(n-1) = q-n*p*(D-p) := by
  simp only [Int.mul_sub,Int.mul_one,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

/-- On a step, the new error is multiplied by two coordinates
of a deterministic signed test. This gives the rank-one correction
to the old product even if the old offset depends on previous steps. -/
theorem one_step (a b c d v x y u w : Int) :
    mix a b c d v (fun e => (x+u*e)*(y+w*e)) =
    mix a b c d v (fun _ => 1)*(x*y+u*w*v) := by
  have eval (e : Int) : (x+u*e)*(y+w*e) =
      (x*y)*1 + (x*w+u*y)*id e + (u*w)*sq e := by
    simp only [id,sq,Int.mul_add,Int.add_mul,Int.mul_one,Int.mul_comm,
      Int.mul_assoc,Int.mul_left_comm]
    omega
  have lin (s t k : Int) :
      mix a b c d v (fun e => s*1+t*id e+k*sq e) =
      s*mix a b c d v (fun _ => 1)+t*mix a b c d v id+k*mix a b c d v sq := by
    simp only [mix,trial,Int.mul_add,Int.add_mul,Int.mul_one,Int.mul_comm,
      Int.mul_assoc,Int.mul_left_comm]
    omega
  simp only [eval]
  rw [lin,unbiased,variance,Int.mul_zero,Int.add_zero,Int.mul_add]
  congr 1 <;> ac_rfl

theorem parent_load (n x p y z w e : Int) (h : p = y+z+w) :
    p*(n+x+e) - y*e - z*e - w*e = p*(n+x) := by
  have t : p*e = y*e+z*e+w*e := by rw [h, Int.add_mul, Int.add_mul]
  rw [Int.mul_add p (n+x), t]
  omega

theorem error_bound (a b m D : Int) (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b=D) (hm : 1 ≤ m) :
    0 ≤ a+m*D ∧ 0 ≤ b+m*D ∧
    a+m*D ≤ (m+1)*D ∧ b+m*D ≤ (m+1)*D ∧
    a*b < (a+m*D)*(b+m*D) := by
  have h₀ := Int.mul_pos (show 0 < m by omega) hD
  have u := Int.mul_nonneg ha (Int.le_of_lt h₀)
  have v := Int.mul_nonneg (Int.le_of_lt h₀) hb
  have k := Int.mul_pos h₀ h₀
  rw [Int.add_mul m 1,Int.one_mul,Int.add_mul a (m*D),Int.mul_add a b,
    Int.mul_add (m*D) b]
  omega

end EndpointB2
