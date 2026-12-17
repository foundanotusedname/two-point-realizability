import Pilot.Paper1Tail.PlanarLatticeTable
import Pilot.Paper1Tail.PlanarKernelCharge
import Pilot.Paper1Tail.PlanarCountField

/-! Total algorithm on the entire lattice. No test here needs a point
outside a verified window in order to decide whether a site is valid. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice.Algorithm
set_option maxHeartbeats 2000000
abbrev Marks := Pool Site × Cloud
abbrev Aux := (Post → ℝ) × (Post → ℝ)
variable (B J ε φ Λ : ℝ) (r : Priorities) (w : Marks)

def L (n : Post) := level B r w.1 n.1 n.2

def X (n : Post) := spot B r w.2 n.1 n.2

def P (n : Post) := incoming B J r w.1 n (L B r w n)

def T (n : Post) := triples B J r w.1 n (L B r w n)

def W (n : Post) := chargeWeight B J ε r (X B r w) n (L B r w n)

def baseLoad (n : Post) := φ * mass B r 0 n.2 / 4

def rates := arrows recipient (fun n b => bary (displacement (X B r w) recipient n b))

def V := variance Λ (T B J r w) (W B J ε r w)

def beta (v : Post → ℝ) (n : Post) :=
  rates B r w n (Planar.select (0:Triple) (T B J r w) (W B J ε r w) v n)

def total (k : ℕ) (v : Aux) (a : Site) :=
  Planar.count k (L B r w) (P B J r w) (beta B J ε r w v.1) (baseLoad B φ r)
    (V B J ε Λ r w) (Field.fiber a) v.2

theorem layered (hc : completed B r w.1) : Layered (L B r w) (P B J r w) := by
  intro n m hm
  unfold P at hm
  cases he : L B r w n with
  | zero => simp [he,incoming] at hm
  | succ j =>
    rw [he] at hm
    exact congrArg Nat.succ ((incoming_iff hc n m).mp hm).2.2

theorem predecessor_distance (hc : completed B r w.1) (n : Post) (m : Post) (hm : m ∈ P B J r w n) :
    dist (point m.2) (point n.2) ≤ span B J (L B r w m) := by
  have he := layered B J r w hc n m hm
  rw [P,← he] at hm
  exact ((incoming_iff hc n m).mp hm).1

#print axioms layered
#print axioms predecessor_distance
end Paper1Tail.Planar.Lattice.Algorithm
end
