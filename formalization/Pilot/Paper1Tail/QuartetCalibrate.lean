import Pilot.Paper1Tail.QuartetDecay
import Pilot.Paper1Tail.QuartetBaseLaw
import Pilot.Paper1Tail.QuartetCoefficient

/-! The compensation parameters are chosen from the law of the actual
infinite matching, with no assumed bounds on its intensities. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Full.AnchorDensity Paper1Full.RiskSummability Paper1Tail.QuartetMesh
noncomputable section
namespace Paper1Tail.Pairing
variable {d : ℕ} {D : Finset (Grid d)}

theorem baseRate_bound (hD : D ⊆ box d 1) {z : Grid d} (hr : 32 ≤ ‖z‖) :
    baseRate D z ≤ (16384:ℝ)^d / (‖z‖^2)^d := by
  have h := edge_bound hD (x:=0) (y:=z) (by simpa using hr)
  rw [sub_zero] at h
  unfold baseRate
  exact (half_le_self measureReal_nonneg).trans h

theorem calibrated (hd : 3 ≤ d) (hD : D ⊆ box d 1) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ A L₀ : ℝ, 0 < A ∧ 200000 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ e : Grid d, ‖e‖ ≤ 1 →
    (∀ z, 0 ≤ correction (baseRate D) A L e z ∧
      correction (baseRate D) A L e z ≤ 5^d * (A/(‖z‖^2)^d)) ∧
    (Function.support (coeff (baseRate D) A L ρ e)).Finite ∧
    (∀ z, 0 ≤ coeff (baseRate D) A L ρ e z) ∧
    (∀ z, ‖z‖ < L → baseRate D z ≤ coeff (baseRate D) A L ρ e z) ∧
    (∀ z, L ≤ ‖z‖ → coeff (baseRate D) A L ρ e z = 0) ∧
    0 < coeff (baseRate D) A L ρ e e := by
  obtain ⟨A,L₀,hA,hL,h⟩ := coefficient_control hd (show (0:ℝ) ≤ 16384^d by positivity) hr
  refine ⟨A,L₀,hA,hL,fun L hl e he => h L hl e he _ (baseRate_nonneg D) ?_⟩
  intro z hz
  exact baseRate_bound hD (by linarith)

#print axioms baseRate_bound
#print axioms calibrated
end Paper1Tail.Pairing
end
