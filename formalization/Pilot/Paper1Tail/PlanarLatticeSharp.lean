import Pilot.Paper1Tail.PlanarFillCritical
import Pilot.Paper1Tail.PlanarLatticeJoint
import Pilot.Paper1Closure.RigidityRecovery

/-! Paper 1, Critical tails (ii). Every real density strictly between
zero and one is allowed. The recovery map works for every stationary
binary law with these moments. -/
open MeasureTheory Paper1Full.Resampling Paper1.Boxes Paper1.Closure Paper1.Closure.Rigidity
open Paper1Tail.Planar.Lattice Paper1Tail.PlanarFill Paper1Tail.QuartetSwitch
open scoped Real Classical
noncomputable section
namespace Paper1Tail
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 260000

theorem critical_planar {φ : ℝ} (hφ : 0 < φ) (h₁ : φ < 1) :
    ∃ K : Grid 2 → ℝ, CriticalFactor φ K ∧ FinitaryCovariance φ K ∧ K 0 = φ*(1-φ) ∧
      (∀ y, y ≠ 0 → K y ≤ 0) ∧ (∀ i, K (unitVec i) < 0) ∧
      ∀ μ : Measure (Paper1.Closure.Field 2), BinaryLaw φ K μ → ∀ A : Finset (Grid 2),
        ∃ f : Exterior A → ℝ, Measurable f ∧
          ∀ᵐ ω ∂μ, f (fun x => ω x.val) = ∑ x ∈ A, readAt x ω := by
  obtain ⟨J,δ,ε,k,h⟩ := calibration_exists
  obtain ⟨B,hB,hn,hR⟩ := physical_scale hφ h₁ k J
  have he : 0 < ε := h.2.1.trans_le h.2.2.2.1
  have hl : 0 ≤ 1/low J δ ε := (one_div_pos.mpr (positive_low h)).le
  have hg := regular_ae hB
  have data := algorithm_critical (k:=k) (A:=Algorithm.enlargement J) le_rfl h.1 hB hφ h₁ he
    h.2.2.2.2.2.1 hl
    (hg.mono fun _ hr a ha => (Algorithm.joint_valid hr hB h hφ h₁ hn a ha).mono fun _ hv => hv.1)
    (hg.mono fun _ hr => Algorithm.joint_mean hr hB h hφ h₁ hn)
    (hg.mono fun _ hr => Algorithm.joint_cross hr hB h hφ h₁ hn)
    (hg.mono fun g hr => (Algorithm.joint_valid hr hB h hφ h₁ hn (bottomOwner B g 0)
      ⟨0,(bottom_partition hB g 0 _).mpr rfl⟩).mono fun _ hv => hv.2) hR
  obtain ⟨hf,hfin,h₀,_,hneg,hu⟩ := data
  refine ⟨_,hf,hfin,h₀,hneg,fun i => hu _ ?_,fun μ hμ A => number_rigid hμ hf.1 hf.2.1.tsum_eq A⟩
  simpa only [dist_zero_right] using unit_distance i

#print axioms critical_planar
end Paper1Tail
end
