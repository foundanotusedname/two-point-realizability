import Pilot.Paper1Tail.PlanarLatticeTable
import Pilot.Paper1Tail.PlanarBallotLocal

/-! Local changes preserve each finite search and the complete list of
candidate predecessors. Membership uses a finite vote prefix only. -/
open MeasureTheory Finset Paper1Tail.Kernel
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2000000
variable {B J R : ℝ} {k : ℕ} {r r' : Priorities} {u u' : Pool Site}
  (hB : 100 ≤ B)
  (he : ∀ i ≤ k+1, ∀ y, dist (point y) 0 ≤ R → (mesh point B r i y ↔ mesh point B r' i y))
  (hu : ∀ c j y, dist (point y) 0 ≤ R → u (c,j,y) = u' (c,j,y))

theorem search_distance {x v : Site} {s : ℝ} (h : v ∈ disk s) :
    dist (point (x+v)) (point x) ≤ s := by
  rw [dist_comm,← offset_dist,add_sub_cancel_left]
  exact disk_mem.mp h

theorem triple_distance {n : Post} {j : ℕ} {b : Triple} (h : b ∈ triples B J r u n j) (t : Fin 3) :
    dist (point (recipient n b t).2) (point n.2) ≤ span B J j := by
  have ht : b t ∈ search B J r u (n.1.succAbove t) n.2 j := Fintype.mem_piFinset.mp h t
  exact search_distance (mem_filter.mp ht).1

include hB he hu

theorem ticket_local {x : Site} {j : ℕ} (c : Fin 4) (hj : j+1 ≤ k)
    (hx : dist (point x) 0 + 10*(B*100^k) ≤ R) : ticket B r u c x j ↔ ticket B r' u' c x j := by
  have hb : 0 < B := by linarith
  have hs (n : ℕ) (hn : n ≤ j+1) :
      readLine (voter B r x) c u ∈ survives (offset B r x) (options B r x) (weight B r x) n ↔
      readLine (voter B r' x) c u' ∈ survives (offset B r' x) (options B r' x) (weight B r' x) n := by
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have h : i < n := mem_range.mp hi
    exact not_iff_not.mp (rejected_local hB he hu hx c (by omega : i+1 ≤ k))
  exact and_congr (he 1 (by omega) x (by linarith [show 0 < B*100^k by positivity]))
    (and_congr (hs j (Nat.le_succ _)) (not_congr (hs (j+1) le_rfl)))

theorem search_local {x : Site} {j : ℕ} (c : Fin 4) (hj : j+2 ≤ k)
    (hx : dist (point x) 0 + span B J j + 10*(B*100^k) ≤ R) :
    search B J r u c x j = search B J r' u' c x j := by
  apply filter_congr
  intro v hv
  exact ticket_local hB he hu c hj (by
    linarith [search_distance (x:=x) hv,dist_triangle (point (x+v)) (point x) 0])

theorem triples_local {n : Post} {j : ℕ} (hj : j+2 ≤ k)
    (hx : dist (point n.2) 0 + span B J j + 10*(B*100^k) ≤ R) :
    triples B J r u n j = triples B J r' u' n j := by
  unfold triples
  exact congrArg Fintype.piFinset (funext fun t => search_local hB he hu (n.1.succAbove t) hj hx)

theorem incoming_local {n : Post} {j : ℕ} (hj : j ≤ k)
    (hx : ∀ i < j, dist (point n.2) 0 + span B J i + 10*(B*100^k) ≤ R) :
    incoming B J r u n j = incoming B J r' u' n j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [incoming,incoming]
    apply filter_congr
    intro m hm
    have hd := around_mem.mp (mem_product.mp hm).2
    exact ticket_local hB he hu m.1 hj (by
      linarith [hx j (Nat.lt_succ_self _),dist_triangle (point m.2) (point n.2) 0])

#print axioms search_distance
#print axioms triple_distance
#print axioms ticket_local
#print axioms search_local
#print axioms triples_local
#print axioms incoming_local
end Paper1Tail.Planar.Lattice
end
