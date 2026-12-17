import Pilot.Paper1Tail.PlanarBridgeSites
import Pilot.Paper1Tail.PlanarBridgeCharge

/-! The actual normalized draw picks a strictly positive weight. Its
triangle is admissible, so the total coefficient sent to any single
site is in absolute value at most one. No mesh hypothesis is needed. -/
open MeasureTheory Metric Finset Paper1Tail.Kernel Paper1Tail.Planar.Lattice
open Paper1Phase.FluxReal Paper1Full.Resampling
noncomputable section
namespace Paper1Tail.Planar.Bridge
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 1900000
variable {ε B J : ℝ} {r : Priorities} {u : Pool Site}
  (Y : Post → Plane) (he : 0 < ε) (hε : closedBall equilateral ε ⊆ {t | Good t})
  (hB : 0 < B) (hJ : 0 < J)
include he hε hB hJ

theorem site_rate {n : Post} {p : Triple} (hp : siteValue B J ε r u Y n p ≠ 0) (m : Post) :
    |siteArrow Y n p m| ≤ 1 := by
  let R := J * (B * 100 ^ siteLevel B r u n)
  have hc : candidate ε R (Y n) (fun j => Y (recipient n p j)) ≠ 0 := by
    unfold siteValue chargeWeight Paper1Tail.Planar.entry at hp
    exact right_ne_zero_of_mul hp
  obtain ⟨a,t,ha,ht,hy⟩ := candidate_witness he hε (show 0 < R by unfold R; positivity) hc
  have hd : displacement Y recipient n p = fun j => a • t j := by
    funext j
    have hj : Y (recipient n p j) = Y n + a • t j := congrFun hy j
    rw [displacement,hj,add_sub_cancel_left]
  unfold siteArrow
  apply arrows_bound
  · intro j
    rw [hd,bary_dilate t ha.ne']
    exact le_trans (by norm_num) (ht.2.1 j).1.le
  · simp only [hd,bary_dilate t ha.ne']
    exact bary_sum t ht.1

theorem chosen_rate (d : Triple) {ω : Post → ℝ} {n : Post}
    (hz : 0 < ∑ p ∈ siteTable B J r u n, siteValue B J ε r u Y n p)
    (hω : ω n ∈ Set.Ico (0:ℝ) 1) (m : Post) :
    |siteArrow Y n (Paper1Tail.Planar.select d (siteTable B J r u) (siteValue B J ε r u Y) ω n) m| ≤ 1 := by
  have hp := table_mem d (siteTable B J r u n) (siteValue B J ε r u Y n) hz hω
  exact site_rate Y he hε hB hJ hp.2.ne' m

theorem chosen_rate_ae (d : Triple) {n : Post}
    (hz : 0 < ∑ p ∈ siteTable B J r u n, siteValue B J ε r u Y n p) :
    ∀ᵐ ω ∂iid uniform Post, ∀ m,
      |siteArrow Y n (Paper1Tail.Planar.select d (siteTable B J r u) (siteValue B J ε r u Y) ω n) m| ≤ 1 := by
  filter_upwards [select_mem d (siteTable B J r u) (siteValue B J ε r u Y) n hz] with ω hω
  exact site_rate Y he hε hB hJ hω.2.ne'

#print axioms site_rate
#print axioms chosen_rate
#print axioms chosen_rate_ae
end Paper1Tail.Planar.Bridge
end
