import Pilot.Paper1Tail.QuartetCalibrate
import Pilot.Paper1Tail.QuartetSelect

/-! Simultaneous calibration of the actual matching and the disjoint request process. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1Tail.QuartetMesh Paper1Tail.Pairing
noncomputable section
namespace Paper1Tail.Request
variable {K d : ℕ} {L A : ℝ} {e : Grid d} {D : Finset (Grid d)}

theorem correction_far (a : Grid d → ℝ) (A L : ℝ) (e z : Grid d)
    (hz : correction a A L e z ≠ 0) : L ≤ ‖z‖ := by
  by_contra hn
  simp [correction,hn] at hz

theorem parameters (hd : 3 ≤ d) (hD : D ⊆ box d 1) (he : ‖e‖ ≤ 1) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (K : ℕ) (A L : ℝ), 0 < K ∧ 0 < A ∧ 200000 ≤ L ∧ 2*(K:ℝ) ≤ L ∧
      (∀ t : Ticket d, (source d).real (chosen K A L e (correction (baseRate D) A L e) t) =
        targetRate A L e (correction (baseRate D) A L e) t) ∧
      (Function.support (coeff (baseRate D) A L ρ e)).Finite ∧
      (∀ z, 0 ≤ coeff (baseRate D) A L ρ e z) ∧
      (∀ z, ‖z‖ < L → baseRate D z ≤ coeff (baseRate D) A L ρ e z) ∧
      (∀ z, L ≤ ‖z‖ → coeff (baseRate D) A L ρ e z = 0) ∧
      0 < coeff (baseRate D) A L ρ e e := by
  obtain ⟨A,L₀,hA,hl,h⟩ := calibrated hd hD hr
  obtain ⟨K,hk,hc,hb⟩ := choose_colours d A
  let L := max L₀ (2*(K:ℝ))
  have hl' : L₀ ≤ L := le_max_left _ _
  have hk' : 2*(K:ℝ) ≤ L := le_max_right _ _
  obtain ⟨hp,hrest⟩ := h L hl' e he
  exact ⟨K,A,L,hk,hA,hl.trans hl',hk',chosen_prob (by omega) (hl.trans hl') hk' hc hb
    hA.le he hp (correction_far _ _ _ _),hrest⟩

#print axioms correction_far
#print axioms parameters
end Paper1Tail.Request
end
