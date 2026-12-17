import Pilot.Paper1Boxes.OldGroups

/-! The two coordinate arrows and the exact diameter in the box proposition. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1.Boxes.Greedy Paper1.Boxes.ShellGroups
open scoped Classical
noncomputable section
namespace Paper1.Boxes.OldGroups
variable {d q : ℕ}

def axis (d j : ℕ) : Grid d := fun i => if i.val = j then 1 else 0

def height (hd : 2 ≤ d) : Grid d →+ ℤ where
  toFun x := x ⟨0,by omega⟩ + x ⟨1,by omega⟩
  map_zero' := by simp
  map_add' := by intro x y; simp only [Pi.add_apply]; abel

theorem axis_mem (d : ℕ) {j : ℕ} (hj : j < 2) : axis d j ∈ square d 1 := by
  rw [square_mem]
  constructor
  · intro i
    simp only [axis]
    split <;> norm_num
  · intro i hi
    simp [axis,show i.val ≠ j by omega]

theorem axes_ne (hd : 2 ≤ d) : axis d 0 ≠ axis d 1 := by
  intro h
  have hh := congrFun h ⟨0,by omega⟩
  norm_num [axis] at hh

def side (q : ℕ) : ℕ := ⌈Real.sqrt (q : ℝ)⌉₊

def diameter (q : ℕ) : ℕ := 6*(4*side q)+2

theorem side_bound (q : ℕ) : q ≤ side q * side q := by
  have h : Real.sqrt (q : ℝ) ≤ (side q : ℝ) := Nat.le_ceil _
  have h' := mul_self_le_mul_self (Real.sqrt_nonneg _) h
  rw [Real.mul_self_sqrt (by positivity)] at h'
  exact_mod_cast h'

theorem diameter_bound (q : ℕ) : q ≤ diameter q * diameter q := by
  have h : side q ≤ diameter q := by unfold diameter; omega
  exact (side_bound q).trans (Nat.mul_le_mul h h)

def partition (q : ℕ) (w : Grid d → Label) := rule q (side q) (axis d 0) (axis d 1) w

theorem partition_shift (q : ℕ) (z : Grid d) (w : Grid d → Label) (x : Grid d) :
    partition q w (z+x) = partition q (fun t => w (z+t)) x := rule_shift _ _ _ _ _ _ _

theorem partition_read [NeZero q] (hd : 2 ≤ d) (x : Grid d) :
    Readable (iid siteLaw (Grid d)) (fun w => partition q w x) := by
  exact rule_read (s:=side q) (height hd) (by simp [height,axis]) (by simp [height,axis])
    (axes_ne hd) x

theorem partition_full [NeZero q] (hd : 2 ≤ d) :
    ∀ᵐ w ∂iid siteLaw (Grid d), FullGroups q (diameter q) (absGroup (partition q w)) := by
  exact rule_full hd (side_bound q) (height hd) (by simp [height,axis]) (by simp [height,axis])
    (axes_ne hd) (axis_mem _ (by decide)) (axis_mem _ (by decide))

#print axioms axis
#print axioms height
#print axioms axis_mem
#print axioms axes_ne
#print axioms side
#print axioms diameter
#print axioms side_bound
#print axioms diameter_bound
#print axioms partition
#print axioms partition_shift
#print axioms partition_read
#print axioms partition_full
end Paper1.Boxes.OldGroups
end
