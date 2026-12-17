import Pilot.Paper2Full.GrandDivergence

/-! Exact grand canonical exclusion by testing a constant sequence. -/
open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1800000
variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α z : ℝ} {k : Space d → ℝ} {p q : Space d → ℝ≥0∞}

theorem grand_exclusion (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hn : ∀ x, 0 ≤ k x) (hm : (∫ x, k x) = 1)
    (hz : IsPair P Z ρ (fun x => 1+α*targetKernel k x))
    (hp : Measurable p) (hq : Measurable q) (hsp : ∀ x, p (-x) = p x) (hsq : ∀ x, q (-x) = q x)
    (hneg : (∫⁻ u, q u) ≠ ∞) (hzn : 0 < z) :
    ¬ (∀ R : ℝ, 0 < R → Resamples P Z (cube d R) (volume.restrict (cube d R))
      (ENNReal.ofReal z) (field (diff p) (diff q)) (interaction (diff p) (diff q))) := by
  intro hu
  apply not_tendsto_const_atTop (∫ u, |signedPotential p q u|) (atTop : Filter ℕ)
  refine grand_divergence hr ha hs hc hn hm hz (Ξ:=fun _ => Ω) (fun _ => P) (fun _ => Z)
    (δ:=fun _ => 0) (z:=fun _ => z) (fun _ => p) (fun _ => q) (fun _ x => 1+α*targetKernel k x)
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) (fun _ _ _ => tendsto_const_nhds)
    (fun _ => hz) (fun _ => hp) (fun _ => hq) (fun _ => hsp) (fun _ => hsq)
    (fun _ => hneg) (fun _ => hzn) (fun _ => hu) ?_
  exact Eventually.of_forall fun _ => ae_of_all _ fun _ => by simp

#print axioms grand_exclusion
end Paper2.WindowGNZ
end
