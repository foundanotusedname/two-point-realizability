import TwoPoint.Law

/-! Exact finite-window identities for positive-temperature obstructions.
All laws are unnormalised. The ratio s = a/b is the dimer attenuation.
No independence or reflection invariance of the three-site law is assumed. -/
namespace TP.GibbsTriple
inductive Site where
  | l | c | r
deriving DecidableEq
open Site
abbrev Word := Site → Bool
variable {m : Law Word} {a b k : Int}

def outer (x : Word) := if x l = x r then (1:Int) else 0
def flat (x : Word) := if x l = x c ∧ x c = x r then (1:Int) else 0
def alt (x : Word) := if x l = x r ∧ x l ≠ x c then (1:Int) else 0

theorem flat_poly (x : Word) :
    flat x = 1 + (-1)*event l l x + (-1)*event c c x + (-1)*event r r x +
      event l c x + event c r x + event l r x := by
  unfold flat event bit
  cases x l <;> cases x c <;> cases x r <;> decide

theorem outer_poly (x : Word) :
    outer x = 1 + (-1)*event l l x + (-1)*event r r x + 2*event l r x := by
  unfold outer event bit
  cases x l <;> cases x r <;> decide

theorem split_outer (hm : FiniteLaw m) : m outer = m flat + m alt := by
  have h : outer = fun x => flat x + alt x := by
    funext x
    unfold outer flat alt
    cases x l <;> cases x c <;> cases x r <;> decide
  rw [h,hm.plus]

def Fits (m : Law Word) (a b : Int) :=
  (∀ i, 2*m (event i i) = mass m) ∧
  8*b*m (event l c) = (2*b-a)*mass m ∧
  8*b*m (event c r) = (2*b-a)*mass m ∧
  4*m (event l r) = mass m

theorem identities (hm : FiniteLaw m) (ht : Fits m a b) :
    4*b*m flat = (b-a)*mass m ∧ 4*b*m alt = (b+a)*mass m := by
  obtain ⟨hd,h1,h2,h3⟩ := ht
  have ff : m flat = mass m + (-1)*m (event l l) + (-1)*m (event c c) +
      (-1)*m (event r r) + m (event l c) + m (event c r) + m (event l r) := by
    rw [show flat = _ from funext flat_poly]
    simp only [hm.plus, hm.mul, mass]
  have oo : m outer = mass m + (-1)*m (event l l) + (-1)*m (event r r) +
      2*m (event l r) := by
    rw [show outer = _ from funext outer_poly]
    simp only [hm.plus, hm.mul, mass]
  have hl := hd l
  have hc := hd c
  have hr := hd r
  have os : 2*(m flat + m alt) = mass m := by rw [← split_outer hm]; omega
  have os' := congrArg (fun z => b*z) os
  have h4 := congrArg (fun z => b*z) h3
  have h5 := congrArg (fun z => b*z) hl
  have h6 := congrArg (fun z => b*z) hc
  have h7 := congrArg (fun z => b*z) hr
  have h8 := congrArg (fun z => b*z) ff
  simp only [Int.mul_add,Int.mul_assoc,Int.mul_neg,Int.neg_mul,Int.mul_one,Int.one_mul,
    Int.mul_left_comm b 2,Int.mul_left_comm b 4,Int.sub_mul,Int.add_mul] at *
  omega

/-- Integrated cost of flipping the middle spin. -/
theorem necessary (hm : FiniteLaw m) (hp : 0 < mass m) (ht : Fits m a b)
    (hb : 0 < b) (odds : m alt ≤ k*m flat) : b+a ≤ k*(b-a) := by
  obtain ⟨h₁,h₂⟩ := identities hm ht
  apply Int.le_of_mul_le_mul_left _ hp
  have e := Int.mul_le_mul_of_nonneg_left odds (show 0 ≤ 4*b by omega)
  rw [h₂, Int.mul_left_comm, h₁] at e
  simpa only [Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] using e

theorem critical (hm : FiniteLaw m) (hp : 0 < mass m) (ht : Fits m b b)
    (hb : 0 < b) (k : Int) : ¬m alt ≤ k*m flat := by
  intro e
  have h := necessary hm hp ht hb e
  rw [Int.sub_self,Int.mul_zero] at h
  omega

end TP.GibbsTriple
