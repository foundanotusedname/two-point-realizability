import Pilot.Paper2Full.WindowEntropy

/-! Volume-normalized relative entropy on cubes in Euclidean space. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess InformationTheory
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Rare
variable {d : ℕ} {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {P : Measure Ω} {Q : Measure Ψ} {Z : Ω → Measure (Space d)} {Y : Ψ → Measure (Space d)}
variable {ρ α : ℝ} {k : Space d → ℝ}

/-- Open cube centered at the origin with side length L. -/
def cube (d : ℕ) (L : ℝ) : Set (Space d) :=
  (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Metric.ball 0 (L/2)

theorem cube_open (L : ℝ) : IsOpen (cube d L) :=
  Metric.isOpen_ball.preimage (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem cube_nhds {L : ℝ} (h : 0 < L) : cube d L ∈ 𝓝 (0 : Space d) := by
  apply (cube_open _).mem_nhds
  simp only [cube,mem_preimage,map_zero]
  exact Metric.mem_ball_self (half_pos h)

theorem cube_volume {L : ℝ} (h : 0 < L) : 0 < volume (cube d L) ∧ volume (cube d L) < ∞ := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  refine ⟨(cube_open L).measure_pos volume ⟨0,mem_of_mem_nhds (cube_nhds h)⟩,?_⟩
  have hc := (isCompact_closedBall (0 : Fin d → ℝ) (L/2)).image e.symm.continuous
  refine lt_of_le_of_lt ?_ (hc.measure_lt_top (μ:=(volume : Measure (Space d))))
  apply measure_mono
  intro x hx
  exact ⟨e x,Metric.ball_subset_closedBall hx,e.symm_apply_apply x⟩

def ratio (P : Measure Ω) (Z : Ω → Measure (Space d))
    (Q : Measure Ψ) (Y : Ψ → Measure (Space d)) (L : ℝ) : ℝ≥0∞ :=
  klDiv (marginal P Z (cube d L)) (marginal Q Y (cube d L)) / volume (cube d L)

def cubeSup (P : Measure Ω) (Z : Ω → Measure (Space d))
    (Q : Measure Ψ) (Y : Ψ → Measure (Space d)) : ℝ≥0∞ :=
  ⨆ L : {L : ℝ // 0 < L}, ratio P Z Q Y L

theorem ratio_positive [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hm : (∫ x, k x) = 1) (h : IsPair P Z ρ (fun x => 1+α*targetKernel k x))
    (j : IsPair Q Y ρ (fun _ => 1)) {L : ℝ} (hl : 0 < L) : 0 < ratio P Z Q Y L := by
  exact ENNReal.div_pos (marginal_positive hr ha hs hc hm (cube_nhds hl)
    (cube_open _).measurableSet h j).ne' (cube_volume (d:=d) hl).2.ne

theorem cubeSup_positive [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hm : (∫ x, k x) = 1) (h : IsPair P Z ρ (fun x => 1+α*targetKernel k x))
    (j : IsPair Q Y ρ (fun _ => 1)) : 0 < cubeSup P Z Q Y := by
  exact lt_of_lt_of_le (ratio_positive hr ha hs hc hm h j zero_lt_one)
    (le_iSup (fun L : {L : ℝ // 0 < L} => ratio P Z Q Y L) ⟨1,zero_lt_one⟩)

#print axioms cube
#print axioms cube_open
#print axioms cube_nhds
#print axioms cube_volume
#print axioms ratio
#print axioms cubeSup
#print axioms ratio_positive
#print axioms cubeSup_positive
end Paper2.Rare
end
