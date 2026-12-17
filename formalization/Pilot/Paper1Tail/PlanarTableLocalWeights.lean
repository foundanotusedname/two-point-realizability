import Pilot.Paper1Tail.PlanarTableLocal

/-! Stability of the candidate weights under arbitrary external changes.
No lower bound on the normalizer, nor any validity assumption on the
modified location array, is used. -/
open Finset Paper1Tail.Kernel
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 1900000
variable {B J R : ℝ} {k : ℕ} {r r' : Priorities} {u : Pool Site} {w w' : Cloud}
  (hB : 100 ≤ B)
  (he : ∀ i ≤ k+1, ∀ y, dist (point y) 0 ≤ R → (mesh point B r i y ↔ mesh point B r' i y))
  (hw : ∀ c y, dist (point y) 0 ≤ R → w (c,y) = w' (c,y))
include hB he

theorem local_area {x : Site} {j : ℕ} (hj : j ≤ k) (hx : dist (point x) 0 + 10*(B*100^k) ≤ R) :
    area B r x j = area B r' x j := by
  have hb : 0 < B := by linarith
  have ht : 0 < B*100^k := by positivity
  have hp : dist (point (ancestor B r (j+1) x)) 0 + 5*(B*100^k) ≤ R := by
    have h := dist_triangle (point (ancestor B r (j+1) x)) (point x) 0
    rw [dist_comm _ (point x)] at h
    linarith [ancestor_bound r hB j x,radius_mono hj hB]
  rw [area,area,← ancestor_local hB he (by omega : j+1 ≤ k+1) (x:=x) (by linarith),
    mass,mass,sites_local hB he hj hp]

theorem pay_local {x : Site} {j : ℕ} (hj : j+1 ≤ k) (hx : dist (point x) 0 + 10*(B*100^k) ≤ R) :
    pay B r x j = pay B r' x j := by
  rw [pay,pay,local_area hB he (by omega : j ≤ k) hx,local_area hB he hj hx]

include hw

theorem spot_local {x : Site} (c : Fin 4) (hx : dist (point x) 0 + 10*(B*100^k) ≤ R) :
    spot B r w c x = spot B r' w' c x := by
  have hb : 0 < B := by linarith
  have ht : 0 < B*100^k := by positivity
  rw [spot,spot,sites_local hB he (Nat.zero_le _) (c:=x) (by linarith),hw c x (by linarith)]

theorem chargeWeight_local (ε : ℝ) {n : Post} {j : ℕ} {b : Triple} (hj : j+2 ≤ k)
    (hx : dist (point n.2) 0 + 10*(B*100^k) ≤ R)
    (hy : dist (point n.2) 0 + span B J j + 10*(B*100^k) ≤ R) (ht : b ∈ triples B J r u n j) :
    chargeWeight B J ε r (fun i => spot B r w i.1 i.2) n j b =
      chargeWeight B J ε r' (fun i => spot B r' w' i.1 i.2) n j b := by
  have hd (t : Fin 3) : dist (point (recipient n b t).2) 0 + 10*(B*100^k) ≤ R := by
    linarith [triple_distance ht t,dist_triangle (point (recipient n b t).2) (point n.2) 0]
  have h₁ : (fun t => spot B r w (recipient n b t).1 (recipient n b t).2) =
      fun t => spot B r' w' (recipient n b t).1 (recipient n b t).2 :=
    funext fun t => spot_local hB he hw _ (hd t)
  have h₂ : (fun t => pay B r (recipient n b t).2 (j+1)) =
      fun t => pay B r' (recipient n b t).2 (j+1) := funext fun t => pay_local hB he hj (hd t)
  simp only [chargeWeight,entry]
  rw [spot_local hB he hw _ hx,pay_local hB he (by omega : j+1 ≤ k) hx,h₁,h₂]

#print axioms local_area
#print axioms pay_local
#print axioms spot_local
#print axioms chargeWeight_local
end Paper1Tail.Planar.Lattice
end
