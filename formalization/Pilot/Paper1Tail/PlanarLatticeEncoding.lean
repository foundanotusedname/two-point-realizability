import Pilot.Paper1Tail.PlanarLatticeGraph
import Pilot.Paper1Tail.PlanarLatticeLocal

/-! Offset encoding of any eligible triple, together with the geometric
bound converting point separation into center separation. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2700000
variable {B J : ℝ} {r : Priorities} {z : Scene B r} (hr : regular B r) (hB : 100 ≤ B)
  (hc : completed B r z.1) (hm : ∀ n : Node B r, z.2 n ∈ cell B r n.2)

include hr hB hm in
theorem center_near (n m : Node B r) (j : ℕ)
    (hd : dist (z.2 m) (z.2 n) ≤ 200*(J*(B*100^j))) :
    dist (point m.2.val) (point n.2.val) ≤ span B J j := by
  have h (q : Node B r) : dist (z.2 q) (point q.2.val) < 2*B := by
    simpa only [pow_zero,mul_one] using mem_ball.mp (territory_outer hr hB 0 q.2.val (hm q))
  have h' := dist_triangle (point m.2.val) (z.2 m) (point n.2.val)
  rw [dist_comm (point m.2.val) (z.2 m)] at h'
  have hs : B ≤ B*100^j := by simpa using radius_mono (Nat.zero_le j) hB
  unfold span
  linarith [h m,h n,dist_triangle (z.2 m) (z.2 n) (point n.2.val)]

include hr hB hc hm in
theorem encode (n : Node B r) (q : Fin 3 → Bottom B r)
    (hl : ∀ t, grade B r z (n.1.succAbove t,q t) = grade B r z n + 1)
    (hd : ∀ t, dist (z.2 (n.1.succAbove t,q t)) (z.2 n) ≤ 200*(J*(B*100^(grade B r z n)))) :
    ∃ b ∈ choices B J r z n, ∀ t, target B r n b t = (n.1.succAbove t,q t) := by
  let b : Triple := fun t => (q t).val - n.2.val
  have he (t) : recipient (raw B r n) b t = raw B r (n.1.succAbove t,q t) := by
    simp only [recipient,raw,b,add_sub_cancel]
  refine ⟨b,(triples_iff hc _ _).mpr ?_,fun t => ?_⟩
  · intro t
    rw [he]
    exact ⟨center_near hr hB hm n _ _ (hd t),(q t).property,hl t⟩
  · rw [target,he,as_raw]

include hc in
theorem values_eq (ε : ℝ) {n : Node B r} {b : Triple} (hb : b ∈ choices B J r z n) :
    values B J r z ε n b =
    mass4 (pay B r n.2.val (grade B r z n))
      (fun t => pay B r (target B r n b t).2.val (grade B r z n+1)) *
      candidate ε (J*(B*100^(grade B r z n))) (z.2 n) (fun t => z.2 (target B r n b t)) := by
  have he : (fun t => pay B r (recipient (raw B r n) b t).2 (grade B r z n+1)) =
      fun t => pay B r (target B r n b t).2.val (grade B r z n+1) := by
    funext t
    rw [← (target_spec hc hb t).1]
    rfl
  simp only [values,chargeWeight,entry,as_raw,he]
  rfl

#print axioms center_near
#print axioms encode
#print axioms values_eq
end Paper1Tail.Planar.Lattice
end
