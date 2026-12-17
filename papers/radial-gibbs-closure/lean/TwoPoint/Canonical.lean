import TwoPoint.Law

/-! A finite algebraic version of the cancellation inside each
invariant component. I denotes intensity and H denotes insertion cost. -/
namespace TP.Canonical

variable {X : Type} {m : Law X} {I H : X → Int} {D p : Int}

def defect (D p : Int) (I H : X → Int) (x : X) := (D*I x-p)*H x
def jump (I H : X → Int) (x y : X) := (I x-I y)*(H x-H y)
def pairs (m : Law X) (f : X → X → Int) := m (fun x => m (f x))

theorem inner (hm : FiniteLaw m) (I H : X → Int) (x : X) :
    m (jump I H x) =
    mass m*(I x*H x)+(-(m H))*I x+(-(m I))*H x+m (fun y => I y*H y) := by
  have eq (y : X) : jump I H x y =
      I x * H x + (-I x)*H y + (-H x)*I y + I y*H y := by
    unfold jump
    ipoly
  rw [funext eq,hm.plus,hm.plus,hm.plus,hm.const,hm.mul,hm.mul]
  simp only [Int.mul_neg,Int.neg_mul,Int.mul_comm]

theorem centered (hm : FiniteLaw m) (h : D*m I=p*mass m) (H : X → Int) :
    D * pairs m (jump I H) = 2*(mass m * m (defect D p I H)) := by
  have e : defect D p I H = fun x => D*(I x*H x)+(-p)*H x := by
    funext x
    simp only [defect,Int.add_mul,Int.sub_mul,Int.neg_mul,Int.mul_assoc,Int.sub_eq_add_neg]
  simp only [pairs,inner hm,hm.plus,hm.mul,hm.const,e]
  rw [twice]
  have u := congrArg (fun y => y*m H) h
  simp only [Int.mul_add,Int.mul_neg,Int.neg_mul,Int.mul_left_comm,Int.mul_comm,Int.mul_assoc] at u ⊢
  omega

theorem conditional (hm : FiniteLaw m) (hp : 0 < mass m) (hD : 0 < D)
    (h : D*m I=p*mass m) (ha : ∀ x y, jump I H x y ≤ 0) :
    m (defect D p I H) ≤ 0 := by
  have edge (x : X) : m (jump I H x) ≤ 0 := by
    have t := hm.mono (jump I H x) (fun _ => 0) (ha x)
    rw [hm.const,Int.zero_mul] at t
    exact t
  have t := hm.mono (fun x => m (jump I H x)) (fun _ => 0) edge
  rw [hm.const,Int.zero_mul] at t
  apply Classical.byContradiction
  intro u
  have v := Int.mul_pos hp (show 0 < m (defect D p I H) by omega)
  have q := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hD) t
  rw [show m (fun x => m (jump I H x)) = pairs m (jump I H) by rfl,
    centered hm h] at q
  omega

theorem strict (hm : FiniteLaw m) (hp : 0 < mass m) (hD : 0 < D)
    (h : D*m I=p*mass m) (ha : pairs m (jump I H) < 0) :
    m (defect D p I H) < 0 := by
  have v := Int.mul_neg_of_pos_of_neg hD ha
  rw [centered hm h] at v
  apply Classical.byContradiction
  intro e
  have q := Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ m (defect D p I H) by omega)
  omega

/-- The accumulated costs in an ordered insertion chain count each
mutual energy once. The conditional activity is common to the chain. -/
def internalEnergy (v : X → X → Int) : List X → Int
  | [] => 0
  | a::l => (l.map (v a)).sum + internalEnergy v l

def ext (f : X → Int) (l : List X) := (l.map f).sum
def insertion (v : X → X → Int) (f : X → Int) : List X → Int
  | [] => 0
  | a::l => f a + (l.map (v a)).sum + insertion v f l

theorem chain (v : X → X → Int) (f : X → Int) (l : List X) :
    insertion v f l = ext f l + internalEnergy v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [insertion,internalEnergy,ih]
    simp only [ext,List.map_cons,List.sum_cons]
    omega

end TP.Canonical
