import Pilot.Paper2Full.EntropyDensity

/-! The limit in Paper 2, th:exact, part 3, is strictly positive for
any stationary simple realization with the prescribed factorial moments. -/
open MeasureTheory Filter Paper3.PoissonMarked Paper2.PairProcess
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
open Cox
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ}

theorem specific_positive (hd : 0 < d) (hr : 0 < ρ) (ha : 0 < α)
    (hs : Continuous k) (hc : HasCompactSupport k) (hm : (∫ x, k x) = 1)
    (h : IsPair P Z ρ (fun x => 1+α*targetKernel k x)) :
    ∃ s : ℝ≥0∞, 0 < s ∧ s = cubeSup P Z (law d) (draw (fun _ => ρ)) ∧
      Tendsto (ratio P Z (law d) (draw (fun _ => ρ))) atTop (𝓝 s) :=
  ⟨_,cubeSup_positive hr ha hs hc hm h (parent_pair hd hr.le),rfl,specific_entropy hd h⟩

#print axioms specific_positive
end Paper2.Rare
end
