import Pilot.Paper1Tail.QuartetSwitchCoefficients
import Pilot.Paper1Tail.QuartetSpinPaid

/-! A concrete baseline kernel. One simultaneous choice of parameters
controls the true request rates, the support and all axis inequalities. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.AnchorDensity
open Paper1Full.Conservation Paper1Tail.Reserve Paper1Tail.Pairing
open Paper1Tail.QuartetSpin Paper1Tail.Square Paper1Tail.Request Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.QuartetSwitch
variable {d : ℕ} {i j : Fin d} {K : ℕ} {A L ρ : ℝ}
set_option maxHeartbeats 2300000

def baseline (i j : Fin d) (K : ℕ) (A L ρ : ℝ) (z : Grid d) : ℝ :=
  if z = 0 then 1/4 else -(paid i j K A L ρ z + paid i j K A L ρ (-z))/4

theorem baseline_zero (i j : Fin d) (K : ℕ) (A L ρ : ℝ) : baseline i j K A L ρ 0 = 1/4 :=
  if_pos rfl

theorem baseline_off {z : Grid d} (hz : z ≠ 0) :
    baseline i j K A L ρ z = -(paid i j K A L ρ z + paid i j K A L ρ (-z))/4 :=
  if_neg hz

theorem baseline_parameters (hd : 3 ≤ d) (hij : i ≠ j) (hr : 0 < ρ) (hb : ρ ≤ 1 / (7:ℝ)^d) :
    ∃ (K : ℕ) (A L : ℝ), 0 < K ∧ 0 < A ∧ 200000 ≤ L ∧ 2*(K:ℝ) ≤ L ∧
      (∀ t : Ticket d, (source d).real (chosen K A L (unitVec i) (extraPair i j A L) t) =
        targetRate A L (unitVec i) (extraPair i j A L) t) ∧
      (∀ z, baseline i j K A L ρ (-z) = baseline i j K A L ρ z) ∧
      (Function.support (baseline i j K A L ρ)).Finite ∧
      (∀ z, z ≠ 0 → baseline i j K A L ρ z ≤ 0) ∧
      (∀ a, baseline i j K A L ρ (unitVec a) < 0) := by
  obtain ⟨K,A,L,hK,hA,hL,hk,ht,hf,hc,hs,_⟩ := parameters hd (tiles_box hij) (axis_norm i) hr
  refine ⟨K,A,L,hK,hA,hL,hk,ht,?_⟩
  have hα := sub_nonneg.mpr (hb.trans (horizontal_lower (by omega) hL hk i j A))
  have hβ : 0 ≤ vertical i j K A L := measureReal_nonneg
  apply coefficient_profile (tiles i j) i j _ _ (by linarith : 1 < L) hα hβ hf hc hs
  intro z hz
  rw [baseline_off hz,paid,paid,both_atom,both_atom]
  ring

#print axioms baseline
#print axioms baseline_zero
#print axioms baseline_off
#print axioms baseline_parameters
end Paper1Tail.QuartetSwitch
end
