import Std

/-! Finite ordered displacement identities for B2_SHARP. Direction and
    multiplicity are retained. We work on Z² and clear denominators. -/
namespace B2Repair
abbrev Pt := Int × Int
def sub (x y : Pt) : Pt := (x.1-y.1,x.2-y.2)
def zero : Pt := (0,0)
def atom (x h : Pt) : Int := if x = h then 1 else 0
def K (x h : Pt) := atom x h + atom (sub zero x) h
def F (a x h : Pt) := K x h - K (sub x a) h

def both (u v h : Pt) := atom (sub v u) h + atom (sub u v) h
/-- Signs (+,-) on the ordered edges (0,a) and (x,y). -/
def cross (a x y h : Pt) :=
  both zero x h - both zero y h - both a x h + both a y h

theorem sub_zero (x : Pt) : sub x zero = x := by simp [sub,zero]
theorem reverse_sub (x y : Pt) : sub zero (sub x y) = sub y x := by
  apply Prod.ext <;> simp only [sub,zero] <;> omega

theorem even (x y h : Pt) : K (sub x y) h = K (sub y x) h := by
  unfold K
  rw [reverse_sub, reverse_sub]
  omega

theorem ordered (x y h : Pt) : both x y h = K (sub y x) h := by
  unfold both K
  rw [reverse_sub]

theorem local_lag (a x y h : Pt) : cross a x y h = F a x h - F a y h := by
  simp only [cross,F,ordered,sub_zero]
  omega

theorem disjoint_diag (a x y : Pt) (hx : x ≠ zero) (hy : y ≠ zero)
    (hax : x ≠ a) (hay : y ≠ a) : cross a x y zero = 0 := by
  have nz (u v : Pt) (hu : v ≠ u) : both u v zero = 0 := by
    have h₁ : sub v u ≠ zero := by
      intro eq
      apply hu
      apply Prod.ext <;> simp only [sub,zero,Prod.mk.injEq] at eq <;> omega
    have h₂ : sub u v ≠ zero := by
      intro eq
      apply hu
      apply Prod.ext <;> simp only [sub,zero,Prod.mk.injEq] at eq <;> omega
    simp [both,atom,h₁,h₂]
  rw [cross,nz _ _ hx,nz _ _ hy,nz _ _ hax,nz _ _ hay]
  decide

theorem reflection (a x h : Pt) : F a (sub a x) h = -F a x h := by
  have e : sub (sub a x) a = sub zero x := by
    apply Prod.ext <;> simp only [sub,zero] <;> omega
  unfold F
  rw [e, even a x h, even zero x h, sub_zero]
  omega

/-- A path through any given list of intermediate vertices. -/
def chain (a x w h : Pt) : List Pt → Int
  | [] => cross a x w h
  | y::ys => cross a x y h + chain a y w h ys

theorem telescope (a x w h : Pt) (l : List Pt) :
    chain a x w h l = F a x h - F a w h := by
  induction l generalizing x with
  | nil => exact local_lag a x w h
  | cons y ys ih => rw [chain, local_lag, ih]; omega

theorem repair_step (a z h : Pt) (l : List Pt) :
    chain a z (sub a z) h l = 2*(K z h-K (sub z a) h) := by
  rw [telescope, reflection]
  unfold F
  omega

theorem back (x z : Pt) : sub z (sub z x) = x := by
  apply Prod.ext <;> simp only [sub] <;> omega

/-- Each outer step records its arrival vertex and its inner detour. -/
abbrev Route := List (Pt × List Pt)
def run (x h : Pt) : Route → Int
  | [] => 0
  | (z,l)::zs => chain (sub z x) z (sub (sub z x) z) h l + run z h zs

def dest (x : Pt) : Route → Pt
  | [] => x
  | (z,_)::zs => dest z zs

theorem repair_lag (x h : Pt) (r : Route) : run x h r = 2*(K (dest x r) h - K x h) := by
  induction r generalizing x with
  | nil => simp [run,dest]
  | cons head tail ih =>
    rcases head with ⟨z,l⟩
    rw [run,dest,repair_step,back,ih]
    omega

def mass : List (Int × Route) → Int
  | [] => 0
  | (p,_)::s => p + mass s

def target (x h : Pt) : List (Int × Route) → Int
  | [] => 0
  | (p,r)::s => p*K (dest x r) h + target x h s

def repaired (x h : Pt) : List (Int × Route) → Int
  | [] => 0
  | (p,r)::s => p*run x h r + repaired x h s

theorem finite_lag (x h : Pt) (s : List (Int × Route)) :
    repaired x h s = 2*(target x h s - mass s*K x h) := by
  induction s with
  | nil => simp [repaired,target,mass]
  | cons head tail ih =>
    rcases head with ⟨p,r⟩
    rw [repaired, target, mass, repair_lag,ih,←Int.mul_assoc p 2,
      Int.mul_comm p 2,Int.mul_assoc 2 p, Int.mul_sub p,Int.add_mul]
    omega

theorem exact_repair (x h : Pt) (s : List (Int × Route)) (hw : mass s=0) :
    repaired x h s = 2*target x h s := by rw [finite_lag,hw,Int.zero_mul,Int.sub_zero]

theorem first_long (h : Pt) :
    chain (1,0) (2,0) (-1,0) h [(2,1),(1,1),(0,1),(-1,1)] =
    2*(K (2,0) h-K (1,0) h) := by
  exact repair_step (1,0) (2,0) h [(2,1),(1,1),(0,1),(-1,1)]

-- A coupled pair has integer mass r, of which t is perfectly signed.
def spin (x : Bool) : Int := if x then 1 else -1
def law (r t : Int) (s : Bool) (g : Int → Int → Int) :=
  (r-t)*(g 1 1+g 1 (-1)+g (-1) 1+g (-1) (-1)) +
  2*t*(g 1 (spin s) + g (-1) (-spin s))

theorem pair_nonneg (r t : Int) (s : Bool) (g : Int → Int → Int)
    (lo : 0 ≤ t) (hi : t ≤ r) (hg : ∀ x y, 0 ≤ g x y) : 0 ≤ law r t s g := by
  unfold law
  apply Int.add_nonneg
  · apply Int.mul_nonneg (by omega)
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (hg _ _) (hg _ _)) (hg _ _)) (hg _ _)
  · exact Int.mul_nonneg (by omega) (Int.add_nonneg (hg _ _) (hg _ _))

theorem pair_moments (r t : Int) (s : Bool) :
    law r t s (fun _ _ => 1) = 4*r ∧ law r t s (fun x _ => x)=0 ∧
    law r t s (fun _ y => y)=0 ∧ law r t s (fun x y => x*y)=4*t*spin s := by
  cases s <;> simp [law,spin] <;> omega

theorem proposal (den t lost rho : Int) (ht : 0 ≤ t) (hl : 2*lost ≤ den)
    (hr : 2*t*(den-lost) ≤ rho) : t*den ≤ rho := by
  have := Int.mul_le_mul_of_nonneg_left hl ht
  rw [← Int.mul_assoc,Int.mul_comm t 2] at this
  rw [Int.mul_sub,Int.mul_assoc, Int.mul_assoc] at hr
  rw [Int.mul_assoc] at this
  omega
theorem isolate (den sumQ lost : Int) (small : 32*sumQ ≤ den)
    (overlap : lost ≤ 16*sumQ) : 2*lost ≤ den := by omega

theorem final_budget (L eps eta c e w : Int) (hp : 0 ≤ L) (hc : 0 ≤ c)
    (h₁ : 256*L*eps ≤ c) (h₂ : 1024*L*eta ≤ c)
    (he : e ≤ eps + 4*eta) (hw : w ≤ L*e) : 64*w ≤ c := by
  have := Int.mul_le_mul_of_nonneg_left he hp
  rw [Int.mul_add, ← Int.mul_assoc L 4, Int.mul_comm L 4, Int.mul_assoc] at this
  simp only [Int.mul_assoc] at h₁ h₂
  omega
end B2Repair
#print axioms B2Repair.sub_zero
#print axioms B2Repair.reverse_sub
#print axioms B2Repair.even
#print axioms B2Repair.ordered
#print axioms B2Repair.local_lag
#print axioms B2Repair.disjoint_diag
#print axioms B2Repair.reflection
#print axioms B2Repair.telescope
#print axioms B2Repair.repair_step
#print axioms B2Repair.back
#print axioms B2Repair.repair_lag
#print axioms B2Repair.finite_lag
#print axioms B2Repair.exact_repair
#print axioms B2Repair.first_long
#print axioms B2Repair.pair_nonneg
#print axioms B2Repair.pair_moments
#print axioms B2Repair.proposal
#print axioms B2Repair.isolate
#print axioms B2Repair.final_budget

