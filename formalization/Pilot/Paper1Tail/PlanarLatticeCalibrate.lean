import Pilot.Paper1Tail.PlanarLatticeScene
import Pilot.Paper1Tail.PlanarAveragedCounts
import Pilot.Paper1Tail.PlanarOpen

/-! Choose a single triangle tolerance, scale ratio and rounding range
before selecting the physical bottom scale. The constants are uniform
in both the realization and the exit level. -/
open MeasureTheory Metric Paper1Full.Resampling Paper1Tail.Kernel Finset
open scoped Real Classical
noncomputable section
namespace Paper1Tail.Planar.Lattice
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 250000
variable {B J δ ε : ℝ} {r : Priorities} {k : ℕ}

def calibrated (J δ ε : ℝ) (k : ℕ) :=
  0 < J ∧ 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε ∧ 40000 ≤ δ*J ∧ closedBall equilateral ε ⊆ {u | Good u} ∧
  1 ≤ k ∧ high J ε / low J δ ε ≤ (k:ℝ)^2

theorem positive_low (h : calibrated J δ ε k) : 0 < low J δ ε :=
  low_pos h.1 h.2.1 (h.2.1.trans_le h.2.2.2.1) h.2.2.2.2.2.1

theorem valid_rows (hr : regular B r) (hB : 100 ≤ B) (h : calibrated J δ ε k)
    {z : Scene B r} (hz : legitimate z) :
    (∀ n, 1 ≤ variance (1/low J δ ε) (choices B J r z) (values B J r z ε) n ∧
      variance (1/low J δ ε) (choices B J r z) (values B J r z ε) n ≤ (k:ℝ)^2) ∧
    (∀ n, 0 < ∑ b ∈ choices B J r z n, values B J r z ε n b) ∧
    (∀ n, ∀ b ∈ choices B J r z n, 0 ≤ values B J r z ε n b) := by
  have hl := positive_low h
  obtain ⟨hJ,hd,hd',he,hj,_,_,hk⟩ := h
  have hb := actual_bounds hr hB hz.1 hz.2.1 hz.2.2 hJ hd hd' he hj
  exact ⟨variance_range _ _ hl (fun n => (hb n).2.1) (fun n => (hb n).2.2) hk,
    fun n => hl.trans_le (hb n).2.1,fun n => (hb n).1⟩

theorem calibration_exists : ∃ J δ ε : ℝ, ∃ k : ℕ, calibrated J δ ε k := by
  obtain ⟨ε,he,hs⟩ := regular_ball
  let δ := min ε 1
  have hd : 0 < δ := lt_min he one_pos
  let J := 40000/δ
  have hJ : 0 < J := div_pos (by norm_num) hd
  have hj : 40000 ≤ δ*J := by rw [show δ*J = 40000 by unfold J; field_simp]
  obtain ⟨k,hk,hh,_⟩ := normalized_variance (Z:=high J ε) (low_pos hJ hd he hs)
  exact ⟨J,δ,ε,k,hJ,hd,min_le_right _ _,min_le_left _ _,hj,hs,hk,hh.le⟩

def margin (k : ℕ) (J : ℝ) := Planar.budget k (4*capacity J)

theorem physical_scale {φ : ℝ} (hφ : 0 < φ) (h₁ : φ < 1) (k : ℕ) (J : ℝ) :
    ∃ B : ℝ, 100 ≤ B ∧ margin k J + 1 < min φ (1-φ) * (π/16*B^2) ∧
      (margin k J)^2 < π/16*B^2 * (φ*(1-φ)) := by
  have ht : 0 < 1-φ := sub_pos.mpr h₁
  have h₀ : 0 < min φ (1-φ) * (π/16) := mul_pos (lt_min hφ ht) (by positivity)
  have h₂ : 0 < π/16 * (φ*(1-φ)) := by positivity
  let x := (margin k J + 1) / (min φ (1-φ) * (π/16))
  let y := (margin k J)^2 / (π/16 * (φ*(1-φ)))
  let B := max 100 (max x y)
  have hb : 100 ≤ B := le_max_left _ _
  have hb' : B < B^2 := by nlinarith
  have hx : x < B^2 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hb'
  have hy : y < B^2 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hb'
  refine ⟨B,hb,?_,?_⟩
  · rw [← mul_assoc,mul_comm _ (B^2)]
    exact (div_lt_iff₀ h₀).mp hx
  · exact ((div_lt_iff₀ h₂).mp hy).trans_eq (by ring)

#print axioms positive_low
#print axioms valid_rows
#print axioms calibration_exists
#print axioms physical_scale
end Paper1Tail.Planar.Lattice
end
