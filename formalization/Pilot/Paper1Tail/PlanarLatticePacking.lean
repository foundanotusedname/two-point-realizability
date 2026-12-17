import Pilot.Paper1Tail.PlanarBallot
import Pilot.Paper1Tail.PlanarLatticePositions

/-! Packing for actual exits, on a fixed realization of the hierarchy.
The injection into level cells is only required at the stated level. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical Function
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2200000
variable {B : ℝ} {r : Priorities} {u : Pool Site} (hr : regular B r) (hB : 100 ≤ B)
  (hu : ∀ i, u i ∈ Set.Ico (0:ℝ) 1) (hc : completed B r u)

def upperCell (B : ℝ) (r : Priorities) (j : ℕ) (q : Bottom B r) :=
  territory B r j (ancestor B r (j+1) q.val)

include hr in
theorem cell_subset (q : Bottom B r) (j : ℕ) : cell B r q ⊆ upperCell B r j q := by
  intro x hx
  rw [upperCell,territory_mem]
  induction j with
  | zero => exact ((territory_mem B r).mp hx).trans (bottom_self hr q).symm
  | succ j ih => exact congrArg (up B r (j+1)) ih

include hr hB in
theorem upper_diam (q : Bottom B r) (j : ℕ) {x y : Plane}
    (hx : x ∈ upperCell B r j q) (hy : y ∈ upperCell B r j q) : dist x y < 4*(B*100^j) := by
  let c := ancestor B r (j+1) q.val
  have h₁ := mem_ball.mp (territory_outer hr hB j c hx)
  have h₂ := mem_ball.mp (territory_outer hr hB j c hy)
  linarith [dist_triangle_right x y (point c)]

include hr hB hu hc in
theorem exit_packing {L : ℝ} (hl : 0 ≤ L) (c : Fin 4) (j : ℕ) (x : Plane)
    (T : Finset (Bottom B r)) (ht : ∀ q ∈ T, level B r u c q.val = j)
    (hx : ∀ q ∈ T, ∃ z ∈ cell B r q, dist z x ≤ L*(B*100^j)) :
    (T.card:ℝ) ≤ 16*(L+4)^2 := by
  have hb : 0 < B := by linarith
  refine nearby_packing (s:=B*100^j) T (upperCell B r j) x (by positivity) hl ?_ ?_ ?_ ?_ ?_
  · intro q _
    rw [upperCell,territory_region r hB]
    exact region_meas _
  · intro q hq t ht' hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hne (level_injective hr hB hu c hc j q t (ht q hq) (ht t ht')
      (((territory_mem B r).mp hz).symm.trans ((territory_mem B r).mp hz')))
  · exact fun q _ => (territory_area hr hB (ancestor_mem hr (j+1) q.val)).1
  · exact fun q _ _ hy _ hz => upper_diam hr hB q j hy hz
  · intro q hq
    obtain ⟨z,hz,hd⟩ := hx q hq
    exact ⟨z,cell_subset hr q j hz,hd⟩

include hr hB hu hc in
theorem exit_net (c : Fin 4) (j : ℕ) (x : Plane) :
    ∃ q : Bottom B r, level B r u c q.val = j ∧ ∀ z ∈ cell B r q, dist z x < 4*(B*100^(j+1)) := by
  obtain ⟨q,hq,he⟩ := exit_in_parent hr hB hu c hc (ancestor_mem hr (j+2) (index x))
  refine ⟨q,hq,fun z hz => upper_diam hr hB q (j+1) (cell_subset hr q _ hz) ?_⟩
  exact (territory_mem B r).mpr he.symm

#print axioms cell_subset
#print axioms upper_diam
#print axioms exit_packing
#print axioms exit_net
end Paper1Tail.Planar.Lattice
end
