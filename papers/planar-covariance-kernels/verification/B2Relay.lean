import Std

/-! Algebra of the relayed integer rounding and fixed response cores. -/
namespace B2Relay
set_option maxHeartbeats 1000000

-- A finite signed measure on one coordinate, with moments m0,m1,m2.
abbrev Atom := Int × Int
def m0 : List Atom → Int
 | [] => 0
 | (a,_)::t => a + m0 t
def m1 : List Atom → Int
 | [] => 0
 | (a,x)::t => a*x + m1 t
def m2 : List Atom → Int
 | [] => 0
 | (a,x)::t => a*(x*x) + m2 t

def row (x : Int) : List Atom → Int
 | [] => 0
 | (b,y)::t => b*((x-y)*(x-y)) + row x t

def energy (r : List Atom) : List Atom → Int
 | [] => 0
 | (a,x)::t => a*row x r + energy r t

theorem row_formula (x : Int) (r : List Atom) :
    row x r = x*x*m0 r - 2*x*m1 r + m2 r := by
  induction r with
  | nil => simp [row,m0,m1,m2]
  | cons v t ih =>
    rcases v with ⟨b,y⟩
    rw [row,ih,m0,m1,m2,show (2 : Int) = 1+1 by decide]
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm,Int.mul_one,Int.one_mul]
    omega

theorem inertia (r s : List Atom) :
    energy r s = m2 s*m0 r - 2*m1 s*m1 r + m0 s*m2 r := by
  induction s with
  | nil => simp [energy,m0,m1,m2]
  | cons v t ih =>
    rcases v with ⟨a,x⟩
    rw [energy,ih,row_formula,m0,m1,m2]
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

theorem cutoff (r : List Atom) (mass : m0 r=0) (dip : m1 r=0) :
    energy r r = 0 := by simp [inertia,mass,dip]

-- Test a short relay against any coordinate, or against the constant function.
def stencil (d x y z a b c u v w : Int) :=
    [(d,x),(-2*d,y),(d,z),(-a,u),(-b,v),(-c,w)]

theorem stencil_mass (d x y z a b c u v w : Int) (h : a+b+c=0) :
    m0 (stencil d x y z a b c u v w) = 0 := by
  simp only [stencil,m0]
  omega

theorem stencil_coord (d x y z a b c u v w : Int)
    (h : a*u+b*v+c*w=d*(x-2*y+z)) :
    m1 (stencil d x y z a b c u v w) = 0 := by
  simp only [stencil,m1,Int.neg_mul,Int.mul_assoc] at *
  rw [Int.mul_add,Int.mul_sub,← Int.mul_assoc d 2, Int.mul_comm d 2,Int.mul_assoc] at h
  omega

theorem affine_diff (d x y z u v w a b c e f g i j k : Int)
    (hx : a*u+b*v+c*w=d*x) (hy : e*u+f*v+g*w=d*y) (hz : i*u+j*v+k*w=d*z) :
    (a-2*e+i)*u+(b-2*f+j)*v+(c-2*g+k)*w=d*(x-2*y+z) := by
  simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc]
  rw [Int.mul_add,Int.mul_sub,←Int.mul_assoc d 2,Int.mul_comm d 2,Int.mul_assoc]
  omega

theorem relay_cut (d x y z a b c u v w : Int) (ma : a+b+c=0)
    (co : a*u+b*v+c*w=d*(x-2*y+z)) :
    energy (stencil d x y z a b c u v w) (stencil d x y z a b c u v w) = 0 :=
  cutoff _ (stencil_mass _ _ _ _ _ _ _ _ _ _ ma) (stencil_coord _ _ _ _ _ _ _ _ _ _ co)

theorem final_cut (d x a b c u v w : Int) (ma : a+b+c=d)
    (co : a*u+b*v+c*w=d*x) :
    let q := [(d,x),(-a,u),(-b,v),(-c,w)]
    energy q q = 0 := by
  intro q
  apply cutoff
  · simp only [q,m0]; omega
  · simp only [q,m1,Int.neg_mul]; omega

-- Error of the three remote barycentric coefficients comes only from jitter.
theorem jitter (e x y z a b c : Int) (lin : x-2*y+z=0)
    (h₁ : -e ≤ a ∧ a ≤ e) (h₂ : -e ≤ b ∧ b ≤ e) (h₃ : -e ≤ c ∧ c ≤ e) :
    -4*e ≤ x+a-2*(y+b)+(z+c) ∧ x+a-2*(y+b)+(z+c) ≤ 4*e := by omega

-- Count-based uniformity: a port bit is drawn first, then a uniform subset.
-- u is twice the signed charge, a is the required number before the port.
theorem capacity (k a u o b : Int) (hp : o=0 ∨ o=1)
    (hb : b=0 ∨ b=o) (h : 2*a=k+u+o) (hu : 2-k ≤ u ∧ u ≤ k-2) :
    0 ≤ a-b ∧ a-b ≤ k ∧ 2*(a-b)-k+(2*b-o)=u := by omega

theorem port_mean (k a u o : Int) (h : 2*a=k+u+o) :
    (2*a-k) + (2*(a-o)-k) = 2*u ∧ (2*0-o)+(2*o-o)=0 := by omega

-- The uniform count law can use a cyclic interval instead of all subsets.
-- n ones amongst k rotations imply the displayed spin numerator.
theorem rotation_mean (k n : Int) : n*1+(k-n)*(-1)=2*n-k := by omega

theorem residual_zero (k total u : Int) (h : total = u) :
    k*total-k*u=0 := by rw [h,Int.sub_self]

theorem energy_budget (m c err : Int) (h : 0 ≤ m) (h₁ : m*m*err ≤ c)
    (h₂ : 0 ≤ err) : m*((m-1)*err) ≤ c := by
  have he := Int.mul_nonneg h h₂
  rw [← Int.mul_assoc,Int.mul_sub,Int.sub_mul,Int.mul_one]
  omega

-- Moving each end by at most the local radius changes the quadratic cost mildly.
theorem shift_bound (x u v : Int) :
    (x+u-v)*(x+u-v) ≤ 3*(x*x+u*u+v*v) := by
  have sq (t : Int) : 0 ≤ t*t := by
    by_cases h : 0 ≤ t
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t by omega)
      rwa [Int.neg_mul_neg] at this
  have h₁ := sq (x-u)
  have h₂ := sq (x+v)
  have h₃ := sq (u+v)
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm] at *
  omega

end B2Relay
#print axioms B2Relay.row_formula
#print axioms B2Relay.inertia
#print axioms B2Relay.cutoff
#print axioms B2Relay.stencil_mass
#print axioms B2Relay.stencil_coord
#print axioms B2Relay.affine_diff
#print axioms B2Relay.relay_cut
#print axioms B2Relay.final_cut
#print axioms B2Relay.jitter
#print axioms B2Relay.capacity
#print axioms B2Relay.port_mean
#print axioms B2Relay.rotation_mean
#print axioms B2Relay.residual_zero
#print axioms B2Relay.energy_budget
#print axioms B2Relay.shift_bound


