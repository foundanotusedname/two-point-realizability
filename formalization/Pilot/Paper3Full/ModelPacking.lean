import Pilot.Paper3Full.ModelBallScale
import Pilot.Paper3Full.ModelRadial
import Pilot.Paper3Full.ModelLens
import Pilot.Paper3Full.ModelCapEnergy

/-! Comparison at the actual mass of a radial solution. Both estimates
use the same centered ball. -/
open MeasureTheory Set Paper3.Ghost Paper3.GhostOverlap Paper3.ModelRadial
open Paper3.ModelOptimum Paper3.ModelBallScale
open Paper3.BallSlice (E V V_pos)
noncomputable section
namespace Paper3.ModelPacking
variable {d : ℕ} {b : E d → ℝ} {B : ℝ}

theorem unit_energy (hd : 4 ≤ d) :
    (∫ x, (conv volume (unitKernel d) x)^2) ≤ κ^d * (V d)^3 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (FPS.Z_pos d))
  rw [ModelLens.energy (by omega : 0 < d)]
  exact (mul_le_mul_of_nonneg_left (ModelCapEnergy.cap_energy d hd)
    (pow_nonneg (V_pos d).le 3)).trans_eq (by ring)

theorem packed (hd : 0 < d) (hb : Good volume B b) (hj : unitKernel d ≤ b)
    (hbd : Decreasing b) :
    (∫ x, unitKernel d x * conv volume b x) ≤ overlap volume (unitKernel d)*(∫ x, b x)^2 ∧
    (4 ≤ d → (∫ x, (conv volume b x)^2) ≤ κ^d*B^3) := by
  have hL : V d ≤ ∫ x, b x := (unit_mass d).symm.trans_le (integral_mono (unit_integrable d) hb.int hj)
  obtain ⟨R,hr,he,hc,hm,hjc⟩ := covering hd hL
  have hr0 := zero_lt_one.trans_le hr
  obtain ⟨hg,hs⟩ := ball_comparison hd hb hbd hc (ball_indicator d hr0) hr0.le hjc hm.symm.le
  rw [ball_gain d hr0.le,he] at hg
  refine ⟨hg,fun hd4 => ?_⟩
  rw [ball_energy d hr0.le] at hs
  have hk := (sq_nonneg (7/8:ℝ)).trans kappa_lb.le
  calc
    _ ≤ _ := hs
    _ ≤ (R^d)^3 * (κ^d*(V d)^3) := mul_le_mul_of_nonneg_left (unit_energy hd4) (by positivity)
    _ = κ^d * (∫ x, b x)^3 := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((V_pos d).le.trans hL) hb.mass 3) (pow_nonneg hk _)

theorem exists_packed (hd : 0 < d) {H : ℝ} (hh : H ∈ Ioc (0:ℝ) 1) (hB : 0 < B)
    (hp : ModelDominated.Passes d H B) :
    ∃ b : E d → ℝ, Good volume B b ∧ unitKernel d ≤ b ∧
      b = update volume H B (unitKernel d) b ∧ (∀ x, b (-x) = b x) ∧
      (∫ x, unitKernel d x * conv volume b x) ≤ overlap volume (unitKernel d)*(∫ x, b x)^2 ∧
      (4 ≤ d → (∫ x, (conv volume b x)^2) ≤ κ^d*B^3) := by
  obtain ⟨b,hb,hj,he,_,hev,hmin,_⟩ := ModelDominated.least_of_passes hh hB hp
  exact ⟨b,hb,hj,he,hev,packed hd hb hj (least_decreasing hh hB hb hj he hmin)⟩

#print axioms unit_energy
#print axioms packed
#print axioms exists_packed
end Paper3.ModelPacking
end
