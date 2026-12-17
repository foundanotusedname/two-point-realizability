import Pilot.Paper1Tail.PlanarLatticeEncoding
import Pilot.Paper1Tail.PlanarLatticeDegree

/-! Every source can reach an exiting representative of each requested
color near the prescribed triangle. The bound is uniform over all levels. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 2800000
variable {B J δ : ℝ} {r : Priorities} {z : Scene B r} (hr : regular B r) (hB : 100 ≤ B)
  (hu : ∀ i, z.1 i ∈ Set.Ico (0:ℝ) 1) (hc : completed B r z.1)
  (hm : ∀ n : Node B r, z.2 n ∈ cell B r n.2) (hJ : 0 < J)

theorem ideal_distance (x : Plane) {s : ℝ} (hs : 0 < s) (t : Fin 3) :
    dist (x + (2*s) • equilateral t) x = 2*s := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    equilateral_norm,mul_one]

include hr hB in
theorem pay_bounds (y : Site) (j : ℕ) :
    π/16*(B*100^j)^2 ≤ pay B r y j ∧ pay B r y j ≤ 8*π*(B*100^j)^2 := by
  have h := exitWeight_range (area_pos hB hr y j) (area_ratio hB hr y j).2
  exact ⟨(area_bounds hB hr y j).1.trans h.1,h.2.trans (by linarith [(area_bounds hB hr y j).2])⟩

include hr hB hu hc hm hJ in
theorem near_triple (hd : δ ≤ 1) (hdJ : 40000 ≤ δ*J) (n : Node B r) :
    ∃ b ∈ choices B J r z n, ∀ t,
      dist (z.2 (target B r n b t)) (z.2 n+(2*(J*(B*100^(grade B r z n)))) • equilateral t) ≤
        δ*(J*(B*100^(grade B r z n))) := by
  let j := grade B r z n
  let s := B*100^j
  have hb : 0 < B := by linarith
  have hs : 0 < s := by unfold s; positivity
  let y := fun t => z.2 n+(2*(J*s)) • equilateral t
  have hh (t : Fin 3) := exit_net hr hB hu hc (n.1.succAbove t) (j+1) (y t)
  choose q hq hp using hh
  have hd' (t : Fin 3) : dist (z.2 (n.1.succAbove t,q t)) (y t) ≤ δ*(J*s) := by
    have ht := hp t _ (hm (n.1.succAbove t,q t))
    have he : 4*(B*100^(j+1+1)) = 40000*s := by unfold s; rw [pow_succ,pow_succ]; ring
    rw [he] at ht
    exact ht.le.trans (by rw [← mul_assoc δ J s]; exact mul_le_mul_of_nonneg_right hdJ hs.le)
  have hd'' (t : Fin 3) : dist (z.2 (n.1.succAbove t,q t)) (z.2 n) ≤ 200*(J*s) := by
    have eq : dist (y t) (z.2 n) = 2*(J*s) := ideal_distance _ (by positivity) _
    have hh := dist_triangle (z.2 (n.1.succAbove t,q t)) (y t) (z.2 n)
    linarith [hd' t,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ J*s),show 0 < J*s by positivity]
  obtain ⟨b,hb',he⟩ := encode hr hB hc hm n q hq hd''
  exact ⟨b,hb',fun t => by rw [he]; exact hd' t⟩

include hr hB hu hc hJ in
theorem parents_capacity (n : Node B r) : (parents B J r z n).card ≤ 4*capacity J :=
  card_image_le.trans (incoming_capacity hr hB hu hc hJ _ _)

#print axioms ideal_distance
#print axioms pay_bounds
#print axioms near_triple
#print axioms parents_capacity
end Paper1Tail.Planar.Lattice
end
