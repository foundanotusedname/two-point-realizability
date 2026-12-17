import Pilot.Paper1Tail.PlanarLatticeTiles
import Pilot.Paper1Tail.PlanarPriority
import Pilot.Paper1Tail.QuartetSwitchGeometry
import Pilot.Paper1Full.Conservation

/-! The origin has strictly positive chance to be a bottom center.
Translation invariance and coverage suffice, without a lower bound on
the probability of a particular ordering of the neighboring priorities. -/
open MeasureTheory Paper1Full.Resampling Paper1Full.Conservation Paper1Tail.Kernel
open Paper1Tail.QuartetSwitch Paper1Phase.FluxReal Finset
open scoped Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
set_option maxHeartbeats 2100000

theorem rows_shift (b : Site) : MeasurePreserving (translated b) (rows Site) (rows Site) := by
  have hs : MeasurePreserving (shift b) (iid uniform Site) (iid uniform Site) :=
    ⟨shift_meas b,injective_law uniform _ (fun _ _ h => add_left_cancel h)⟩
  have hm : Measurable (translated b) := measurable_pi_lambda _ fun j =>
    hs.measurable.comp (measurable_pi_apply j)
  refine ⟨hm,Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht)]
  have he : translated b ⁻¹' Set.pi (↑s) t = Set.pi (↑s) (fun i => shift b ⁻¹' t i) := by
    ext r
    simp only [Set.mem_preimage,Set.mem_pi]
    rfl
  rw [he,rows,iid,Measure.infinitePi_pi _ (fun i hi => hs.measurable (ht i hi))]
  exact prod_congr rfl fun i hi => hs.measure_preimage (ht i hi).nullMeasurableSet

theorem unit_distance (i : Fin 2) : dist (point (unitVec i)) 0 = 1 := by
  rw [dist_zero_right,EuclideanSpace.norm_eq]
  fin_cases i <;> norm_num [Fin.sum_univ_two,point_apply,unitVec]

variable {B : ℝ} (hB : 100 ≤ B)
include hB

theorem regular_ae : ∀ᵐ r ∂rows Site, regular B r := mesh_nets point separated hB

theorem origin_center : 0 < rows Site {r | mesh point B r 1 0} := by
  by_contra! hn
  have hz : ∀ᵐ r ∂rows Site, ¬mesh point B r 1 0 := by
    rw [ae_iff]
    simpa using (nonpos_iff_eq_zero.mp hn)
  have ha : ∀ᵐ r ∂rows Site, ∀ x, ¬mesh point B r 1 x := by
    refine ae_all_iff.mpr fun x => ?_
    filter_upwards [(rows_shift x).quasiMeasurePreserving.ae hz] with r hr
    simpa only [mesh_shift,add_zero] using hr
  obtain ⟨r,hr,h⟩ := ((regular_ae hB).and ha).exists
  exact h _ (ancestor_mem hr 1 0)

theorem neighbor_inside {r : Priorities} (hr : regular B r) (hc : mesh point B r 1 0)
    (x : Site) (hx : dist (point x) 0 ≤ 1) : ancestor B r 1 x = 0 := by
  have h : point x ∈ Metric.ball (point 0) (B*100^0/4) := by
    rw [Metric.mem_ball,point_zero,pow_zero,mul_one]; linarith
  have ht := (territory_mem B r).mp (territory_inner hr hB hc h)
  rwa [index_point] at ht

theorem same_cell_pos (i : Fin 2) :
    0 < rows Site {r | ancestor B r 1 0 = ancestor B r 1 (unitVec i)} := by
  have hs : {r | mesh point B r 1 0} ≤ᵐ[rows Site]
      {r | ancestor B r 1 0 = ancestor B r 1 (unitVec i)} := by
    filter_upwards [regular_ae hB] with r hr hc
    exact (neighbor_inside hB hr hc 0 (by rw [point_zero,dist_self]; norm_num)).trans
      (neighbor_inside hB hr hc _ (unit_distance i).le).symm
  exact lt_of_lt_of_le (origin_center hB) (measure_mono_ae hs)

#print axioms rows_shift
#print axioms unit_distance
#print axioms regular_ae
#print axioms origin_center
#print axioms neighbor_inside
#print axioms same_cell_pos
end Paper1Tail.Planar.Lattice
end
