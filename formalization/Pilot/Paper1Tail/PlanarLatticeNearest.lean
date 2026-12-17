import Pilot.Paper1Tail.PlanarLattice

/-! Nearest-parent projection by a bounded search over relative offsets.
A fixed minimizer of each finite relative set resolves distance ties. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1700000

def disk (r : ℝ) : Finset Site := (box 2 ⌈r⌉₊).filter fun a => ‖point a‖ ≤ r

theorem disk_mem {a : Site} {r : ℝ} : a ∈ disk r ↔ ‖point a‖ ≤ r := by
  rw [disk,mem_filter,and_iff_right_of_imp]
  intro ha
  apply (box_mem _).mpr
  intro i
  have hi : ‖point a i‖ ≤ (⌈r⌉₊:ℝ) := (PiLp.norm_apply_le (point a) i).trans (ha.trans (Nat.le_ceil _))
  rw [point_apply,Real.norm_eq_abs,abs_le] at hi
  exact_mod_cast hi

theorem offset_dist (x y : Site) : ‖point (y-x)‖ = dist (point x) (point y) := by
  rw [point_sub,← dist_eq_norm,dist_comm]

def candidates (V : Site → Prop) (r : ℝ) (x : Site) : Finset Site :=
  (disk r).filter (fun u => V (x+u))

def first (s : Finset Site) : Site :=
  if h : s.Nonempty then (s.exists_min_image (fun u => ‖point u‖) h).choose else 0

theorem first_spec (s : Finset Site) (h : s.Nonempty) :
    first s ∈ s ∧ ∀ u ∈ s, ‖point (first s)‖ ≤ ‖point u‖ := by
  unfold first
  rw [dif_pos h]
  exact (s.exists_min_image (fun u => ‖point u‖) h).choose_spec

def parent (V : Site → Prop) (r : ℝ) (x : Site) := x + first (candidates V r x)

theorem parent_spec {V : Site → Prop} {r : ℝ} {x : Site}
    (hc : ∃ y, V y ∧ dist (point x) (point y) ≤ r) :
    V (parent V r x) ∧ dist (point x) (point (parent V r x)) ≤ r ∧
    ∀ y, V y → dist (point x) (point (parent V r x)) ≤ dist (point x) (point y) := by
  have hm (y : Site) (hy : V y) (hd : dist (point x) (point y) ≤ r) : y-x ∈ candidates V r x :=
    mem_filter.mpr ⟨disk_mem.mpr ((offset_dist x y).trans_le hd),by rwa [add_sub_cancel]⟩
  obtain ⟨z,hz,hd⟩ := hc
  obtain ⟨ha,hb⟩ := first_spec _ ⟨_,hm z hz hd⟩
  obtain ⟨he,hv⟩ := mem_filter.mp ha
  have hr : dist (point x) (point (parent V r x)) ≤ r := by
    rw [← offset_dist,parent,add_sub_cancel_left]
    exact disk_mem.mp he
  refine ⟨hv,hr,fun y hy => ?_⟩
  by_cases h : dist (point x) (point y) ≤ r
  · rw [← offset_dist,parent,add_sub_cancel_left,← offset_dist]
    exact hb _ (hm y hy h)
  · exact hr.trans (le_of_not_ge h)

theorem parent_local {V W : Site → Prop} {r : ℝ} {x : Site}
    (he : ∀ y, dist (point x) (point y) ≤ r → (V y ↔ W y)) : parent V r x = parent W r x := by
  have hs : candidates V r x = candidates W r x := by
    apply filter_congr
    intro u hu
    apply he
    rw [← offset_dist,add_sub_cancel_left]
    exact disk_mem.mp hu
  rw [parent,hs,parent]

theorem parent_shift (V : Site → Prop) (r : ℝ) (b x : Site) :
    parent V r (b+x) = b + parent (fun a => V (b+a)) r x := by
  simp only [parent,candidates,add_assoc]

#print axioms disk_mem
#print axioms offset_dist
#print axioms first_spec
#print axioms parent_spec
#print axioms parent_local
#print axioms parent_shift
end Paper1Tail.Planar.Lattice
end
