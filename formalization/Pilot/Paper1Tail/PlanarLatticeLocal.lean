import Pilot.Paper1Tail.PlanarLatticeChildren

/-! Reading ancestry and the full child lists requires a fixed enlargement
of the requested mesh disk. The alternative input need not be regular. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2200000
variable {B R : ℝ} {r u : Priorities} {k : ℕ}
  (hB : 100 ≤ B)
  (he : ∀ i ≤ k+1, ∀ x, dist (point x) 0 ≤ R → (mesh point B r i x ↔ mesh point B u i x))

theorem radius_mono {i : ℕ} (hi : i ≤ k) (hB : 100 ≤ B) : B*100^i ≤ B*100^k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by linarith)

include hB he

omit hB in
theorem up_local {j : ℕ} (hj : j ≤ k) {x : Site} (hx : dist (point x) 0 + B*100^j ≤ R) :
    up B r j x = up B u j x := by
  apply parent_local
  intro y hy
  apply he (j+1) (by omega) y
  have h := dist_triangle (point y) (point x) 0
  rw [dist_comm (point y) (point x)] at h
  linarith

theorem ancestor_local {n : ℕ} (hn : n ≤ k+1) {x : Site}
    (hx : dist (point x) 0 + 3*(B*100^k) ≤ R) : ancestor B r n x = ancestor B u n x := by
  have hb : 0 < B := by linarith
  induction n with
  | zero => rfl
  | succ j ih =>
    change up B r j (ancestor B r j x) = up B u j (ancestor B u j x)
    rw [← ih (by omega)]
    apply up_local he (by omega)
    have h : dist (point x) (point (ancestor B r j x)) ≤ 2*(B*100^k) := by
      cases j with
      | zero => rw [ancestor,dist_self]; positivity
      | succ j =>
        exact (ancestor_bound r hB j x).trans
          (mul_le_mul_of_nonneg_left (radius_mono (by omega : j ≤ k) hB) (by norm_num))
    have ht := dist_triangle (point (ancestor B r j x)) (point x) 0
    rw [dist_comm _ (point x)] at ht
    linarith [radius_mono (by omega : j ≤ k) hB]

theorem sites_local {j : ℕ} (hj : j ≤ k) {c : Site}
    (hc : dist (point c) 0 + 5*(B*100^k) ≤ R) : sites B r j c = sites B u j c := by
  apply filter_congr
  intro x hx
  have hd := (around_mem.mp hx).trans (mul_le_mul_of_nonneg_left (radius_mono hj hB) (by norm_num))
  rw [ancestor_local hB he (by omega : j+1 ≤ k+1) (x:=x)
    (by linarith [dist_triangle (point x) (point c) 0])]

theorem children_local {j : ℕ} (hj : j+1 ≤ k) {c : Site}
    (hc : dist (point c) 0 + 5*(B*100^k) ≤ R) : children B r j c = children B u j c := by
  rw [children,children,← sites_local hB he hj hc]
  apply image_congr
  intro x hx
  have hd := (around_mem.mp (mem_filter.mp hx).1).trans
    (mul_le_mul_of_nonneg_left (radius_mono hj hB) (by norm_num))
  rw [branch,branch,ancestor_local hB he (by omega : j+1 ≤ k+1) (x:=x)
    (by linarith [dist_triangle (point x) (point c) 0])]

#print axioms radius_mono
#print axioms up_local
#print axioms ancestor_local
#print axioms sites_local
#print axioms children_local
end Paper1Tail.Planar.Lattice
end
