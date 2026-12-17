import Pilot.Paper1Tail.PlanarLatticePacking
import Pilot.Paper1Tail.PlanarBridgePack
import Pilot.Paper1Tail.PlanarNormalizer

/-! The finite candidate lists are indexed by displacements from the
source center, even on inputs outside the full-measure event. Testing an
exit uses only the first j+1 votes. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2300000
abbrev Triple := Fin 3 → Site
abbrev Post := Fin 4 × Site
abbrev Node (B : ℝ) (r : Priorities) := Fin 4 × Bottom B r
abbrev Scene (B : ℝ) (r : Priorities) := Pool Site × Positions (Bottom B r)

def span (B J : ℝ) (j : ℕ) := (200*J+4)*(B*100^j)

def raw (B : ℝ) (r : Priorities) (n : Node B r) : Post := (n.1,n.2.val)

def ticket (B : ℝ) (r : Priorities) (u : Pool Site) (c : Fin 4) (x : Site) (j : ℕ) :=
  mesh point B r 1 x ∧ u ∈ leaves (voter B r x) (offset B r x) (options B r x) (weight B r x) c j

def search (B J : ℝ) (r : Priorities) (u : Pool Site) (c : Fin 4) (x : Site) (j : ℕ) :=
  (disk (span B J j)).filter fun v => ticket B r u c (x+v) (j+1)

def triples (B J : ℝ) (r : Priorities) (u : Pool Site) (n : Post) (j : ℕ) : Finset Triple :=
  Fintype.piFinset (fun t : Fin 3 => search B J r u (n.1.succAbove t) n.2 j)

def recipient (n : Post) (b : Triple) (t : Fin 3) : Post := (n.1.succAbove t,n.2+b t)

def incoming (B J : ℝ) (r : Priorities) (u : Pool Site) (n : Post) (j : ℕ) : Finset Post :=
  match j with
  | 0 => ∅
  | i+1 => (univ ×ˢ around (span B J i) n.2).filter fun m => ticket B r u m.1 m.2 i

def pay (B : ℝ) (r : Priorities) (x : Site) (j : ℕ) := exitWeight (area B r x j) (area B r x (j+1))

def chargeWeight (B J ε : ℝ) (r : Priorities) (X : Post → Plane) (n : Post) (j : ℕ) (b : Triple) :=
  entry ε (J*(B*100^j)) (X n) (fun a t => X (recipient n a t)) (pay B r n.2 j)
    (fun a t => pay B r (recipient n a t).2 (j+1)) b

variable {B J : ℝ} {r : Priorities} {u : Pool Site} {j : ℕ}

theorem ticket_iff (hc : completed B r u) (c : Fin 4) (x : Site) (i : ℕ) :
    ticket B r u c x i ↔ mesh point B r 1 x ∧ level B r u c x = i := by
  rw [ticket,leaves_iff,and_iff_left (hc x c)]
  rfl

theorem search_iff (hc : completed B r u) (c : Fin 4) (x v : Site) :
    v ∈ search B J r u c x j ↔ dist (point (x+v)) (point x) ≤ span B J j ∧
      mesh point B r 1 (x+v) ∧ level B r u c (x+v) = j+1 := by
  rw [search,mem_filter,disk_mem,ticket_iff hc,dist_comm,← offset_dist,add_sub_cancel_left]

theorem incoming_iff (hc : completed B r u) (n m : Post) :
    m ∈ incoming B J r u n (j+1) ↔ dist (point m.2) (point n.2) ≤ span B J j ∧
      mesh point B r 1 m.2 ∧ level B r u m.1 m.2 = j := by
  simp only [incoming,mem_filter,mem_product,mem_univ,true_and,around_mem,ticket_iff hc]

theorem triples_iff (hc : completed B r u) (n : Post) (b : Triple) :
    b ∈ triples B J r u n j ↔ ∀ t, dist (point (recipient n b t).2) (point n.2) ≤ span B J j ∧
      mesh point B r 1 (recipient n b t).2 ∧ level B r u (recipient n b t).1 (recipient n b t).2 = j+1 := by
  simp only [triples,Fintype.mem_piFinset,search_iff hc,recipient]

#print axioms ticket_iff
#print axioms search_iff
#print axioms incoming_iff
#print axioms triples_iff
end Paper1Tail.Planar.Lattice
end
