import Pilot.Paper1Tail.BarycentricKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Deterministic area and packing constants. They are independent of
both the level number and the initial length scale. -/
open MeasureTheory Metric Set Paper1Tail.Kernel
open scoped ENNReal Real
noncomputable section
namespace Paper1Tail.Planar
variable {Q : Type} {s L : ℝ}

theorem disk_area (x : Plane) (hs : 0 ≤ s) : volume.real (ball x s) = s^2*π := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs,ENNReal.toReal_ofReal Real.pi_pos.le]

theorem cell_area (x : Plane) (hs : 0 < s) {E : Set Plane}
    (hi : ball x (s/4) ⊆ E) (ho : E ⊆ ball x (2*s)) :
    π/16*s^2 ≤ volume.real E ∧ volume.real E ≤ 4*π*s^2 := by
  have hfin : volume E ≠ ∞ := (measure_mono ho).trans_lt measure_ball_lt_top |>.ne
  have h₁ := measureReal_mono (μ:=volume) hi hfin
  have h₂ := measureReal_mono (μ:=volume) ho measure_ball_lt_top.ne
  rw [disk_area _ (by positivity)] at h₁
  rw [disk_area _ (by positivity)] at h₂
  constructor <;> linarith

theorem child_fraction (hs : 0 < s) {a b : ℝ}
    (hu : a ≤ 4*π*s^2) (hl : π/16*(100*s)^2 ≤ b) :
    a/b ≤ 64/100^2 ∧ 2*a ≤ b := by
  have hp : 0 < π*s^2 := by positivity
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hl
  rw [div_le_iff₀ hb]
  constructor <;> linarith

theorem area_packing (T : Finset Q) (U : Q → Set Plane) (x : Plane) (hs : 0 < s) (hL : 0 ≤ L)
    (hm : ∀ q ∈ T, MeasurableSet (U q)) (hd : (↑T : Set Q).PairwiseDisjoint U)
    (hlo : ∀ q ∈ T, π/16*s^2 ≤ volume.real (U q))
    (hin : ∀ q ∈ T, U q ⊆ ball x (L*s)) : (T.card : ℝ) ≤ 16*L^2 := by
  have h : (⋃ q ∈ T, U q) ⊆ ball x (L*s) := iUnion₂_subset hin
  have ha := measureReal_mono (μ:=volume) h measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd hm (fun q hq => ((measure_mono (hin q hq)).trans_lt
      measure_ball_lt_top).ne),disk_area _ (by positivity)] at ha
  have he := (Finset.sum_le_sum hlo).trans ha
  rw [Finset.sum_const,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_right _ (show 0 < π*s^2 by positivity)
  linarith

theorem nearby_packing (T : Finset Q) (U : Q → Set Plane) (x : Plane) (hs : 0 < s) (hL : 0 ≤ L)
    (hm : ∀ q ∈ T, MeasurableSet (U q)) (hd : (↑T : Set Q).PairwiseDisjoint U)
    (hlo : ∀ q ∈ T, π/16*s^2 ≤ volume.real (U q))
    (hdiam : ∀ q ∈ T, ∀ y ∈ U q, ∀ z ∈ U q, dist y z < 4*s)
    (hne : ∀ q ∈ T, ∃ z ∈ U q, dist z x ≤ L*s) : (T.card : ℝ) ≤ 16*(L+4)^2 := by
  refine area_packing T U x hs (by positivity) hm hd hlo ?_
  intro q hq y hy
  obtain ⟨z,hz,hzx⟩ := hne q hq
  rw [mem_ball]
  linarith [dist_triangle y z x,hdiam q hq y hy z hz]

#print axioms disk_area
#print axioms cell_area
#print axioms child_fraction
#print axioms area_packing
#print axioms nearby_packing
end Paper1Tail.Planar
end
