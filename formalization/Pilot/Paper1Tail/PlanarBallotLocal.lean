import Pilot.Paper1Tail.PlanarBallot
import Pilot.Paper1Tail.PlanarLatticeLocal
import Pilot.Paper1Tail.PlanarVoteLocal

/-! An arbitrary change outside a certified mesh window preserves the
whole failure history up to the requested scale, including nearby sites. -/
open MeasureTheory Paper1Full.Resampling Paper1Tail.Kernel Finset
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2200000
variable {B R : ℝ} {r r' : Priorities} {u u' : Pool Site} {k : ℕ} {x : Site}

def rejected (B : ℝ) (r : Priorities) (u : Pool Site) (c : Fin 4) (x : Site) (j : ℕ) :=
  fails (offset B r x) (options B r x) (weight B r x) j (readLine (voter B r x) c u)

variable (hB : 100 ≤ B)
  (he : ∀ i ≤ k+1, ∀ y, dist (point y) 0 ≤ R → (mesh point B r i y ↔ mesh point B r' i y))
  (hu : ∀ c j y, dist (point y) 0 ≤ R → u (c,j,y) = u' (c,j,y))
  (hx : dist (point x) 0 + 10*(B*100^k) ≤ R)
include hB he hu hx

theorem rejected_local (c : Fin 4) {j : ℕ} (hj : j+1 ≤ k) :
    rejected B r u c x j ↔ rejected B r' u' c x j := by
  have hb : 0 < B := by linarith
  have hn : 0 < B*100^k := by positivity
  have hv : voter B r x j = voter B r' x j :=
    ancestor_local hB he (by omega : j+2 ≤ k+1) (by linarith)
  have hd : dist (point (voter B r x j)) 0 ≤ dist (point x) 0 + 2*(B*100^k) := by
    have h := dist_triangle (point (voter B r x j)) (point x) 0
    rw [dist_comm _ (point x),voter] at h
    rw [voter]
    linarith [ancestor_bound r hB (j+1) x,radius_mono hj hB]
  apply fails_congr
  · rw [offset,offset,Lattice.branch,Lattice.branch,hv,
      ancestor_local hB he (by omega : j+1 ≤ k+1) (x:=x) (by linarith)]
  · rw [options,options,← hv,children_local hB he hj (by linarith)]
  · intro v hm
    have hh : dist (point (voter B r x j+v)) (point (voter B r x j)) ≤ B*100^(j+1) := by
      have hp : dist (point (voter B r x j+v)) (point (up B r (j+1) (voter B r x j+v))) ≤ B*100^(j+1) :=
        parent_bound _ (by positivity) _
      rw [child_parent r hB (show v ∈ children B r j (voter B r x j) from hm)] at hp
      exact hp
    have ht := dist_triangle (point (voter B r x j+v)) (point (voter B r x j)) 0
    rw [weight,weight,← hv,mass,mass,sites_local hB he (by omega : j ≤ k)
      (c:=voter B r x j+v) (by linarith [radius_mono hj hB])]
  · rw [readLine,readLine,← hv]
    exact hu _ _ _ (by linarith)

theorem level_local (c : Fin 4) (hc : ∃ j, rejected B r u c x j) (hl : level B r u c x + 1 ≤ k) :
    level B r u c x = level B r' u' c x := by
  apply firstExit_congr hc
  intro j hj
  change j ≤ level B r u c x at hj
  exact rejected_local hB he hu hx c (by omega)

#print axioms rejected_local
#print axioms level_local
end Paper1Tail.Planar.Lattice
end
