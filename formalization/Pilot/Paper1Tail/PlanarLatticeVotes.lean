import Pilot.Paper1Tail.PlanarLatticeChildren

/-! The actual vote read by each starting site. The parent index is
absolute and the candidate list consists of relative offsets. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2000000
variable (B : ℝ) (r : Priorities)

def voter (x : Site) (j : ℕ) := ancestor B r (j+2) x

def offset (x : Site) (j : ℕ) := branch B r j (voter B r x j) x

def options (x : Site) (j : ℕ) := children B r j (voter B r x j)

def weight (x : Site) (j : ℕ) (v : Site) := mass B r j (voter B r x j+v)

def area (x : Site) (j : ℕ) := mass B r j (ancestor B r (j+1) x)

theorem weight_nonneg (x : Site) (j : ℕ) (v : Site) (_ : v ∈ options B r x j) :
    0 ≤ weight B r x j v := Nat.cast_nonneg _

theorem weight_self (x : Site) (j : ℕ) : weight B r x j (offset B r x j) = area B r x j := by
  rw [weight,offset,branch,add_sub_cancel,area]

theorem voter_shift (b x : Site) (j : ℕ) : voter B r (b+x) j = b + voter B (translated b r) x j :=
  ancestor_shift B r b _ _

theorem offset_shift (b x : Site) (j : ℕ) : offset B r (b+x) j = offset B (translated b r) x j := by
  simp only [offset,branch,voter_shift,ancestor_shift,add_sub_add_left_eq_sub]

variable {B} (hB : 100 ≤ B)
include hB

theorem offset_mem (x : Site) (j : ℕ) : offset B r x j ∈ options B r x j :=
  mem_image.mpr ⟨x,(sites_mem r hB).mpr rfl,rfl⟩

theorem weight_total (x : Site) (j : ℕ) : ∑ v ∈ options B r x j, weight B r x j v = area B r x (j+1) :=
  children_total r hB j (voter B r x j)

theorem options_shift (b x : Site) (j : ℕ) : options B r (b+x) j = options B (translated b r) x j := by
  rw [options,voter_shift,children_shift r hB,options]

theorem weight_shift (b x : Site) (j : ℕ) (v : Site) :
    weight B r (b+x) j v = weight B (translated b r) x j v := by
  rw [weight,voter_shift,add_assoc,mass_shift r hB,weight]

theorem area_shift (b x : Site) (j : ℕ) : area B r (b+x) j = area B (translated b r) x j := by
  rw [area,ancestor_shift,mass_shift r hB,area]

variable {r} (hr : regular B r)
include hr

theorem area_bounds (x : Site) (j : ℕ) :
    π/16*(B*100^j)^2 ≤ area B r x j ∧ area B r x j ≤ 4*π*(B*100^j)^2 :=
  size_bounds r hB hr (ancestor_mem hr (j+1) x)

theorem area_pos (x : Site) (j : ℕ) : 0 < area B r x j := by
  have hb : 0 < B := by linarith
  exact lt_of_lt_of_le (by positivity) (area_bounds hB hr x j).1

theorem area_ratio (x : Site) (j : ℕ) :
    area B r x j / area B r x (j+1) ≤ 64/100^2 ∧ 2*area B r x j ≤ area B r x (j+1) := by
  have hb : 0 < B := by linarith
  have he := (area_bounds hB hr x (j+1)).1
  rw [show B*100^(j+1) = 100*(B*100^j) by rw [pow_succ]; ring] at he
  exact child_fraction (by positivity) (area_bounds hB hr x j).2 he

#print axioms weight_nonneg
#print axioms weight_self
#print axioms voter_shift
#print axioms offset_shift
#print axioms offset_mem
#print axioms weight_total
#print axioms options_shift
#print axioms weight_shift
#print axioms area_shift
#print axioms area_bounds
#print axioms area_pos
#print axioms area_ratio
end Paper1Tail.Planar.Lattice
end
