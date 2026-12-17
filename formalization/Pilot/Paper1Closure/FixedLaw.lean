import Pilot.Paper1Closure.LegalProjection
import Pilot.Paper1Closure.CorrectedBoxBound

/-! Restriction, correction, and random shift at a fixed integral target. -/
open Paper1.Boxes Paper1Full.Resampling MeasureTheory Finset
noncomputable section
namespace Paper1.Closure
variable {d n k : ℕ} [NeZero n] {μ : Measure (Field d)}

def fixedLaw (μ : Measure (Field d)) (n k : ℕ) [NeZero n] (Y : Finset (Site d n)) : ℝ :=
  avg (sampleLaw μ n) (fun X => correctedLaw X k Y)

theorem fixed_avg (μ : Measure (Field d)) (k : ℕ) (g : Finset (Site d n) → ℝ) :
    avg (fixedLaw μ n k) g = avg (sampleLaw μ n) (fun X => avg (correctedLaw X k) g) := by
  unfold fixedLaw avg
  simp only [sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem fixed_legal [IsProbabilityMeasure μ] (hk : k ≤ n^d) :
    Legal k ((k:ℝ)/(n:ℝ)^d) (fixedLaw μ n k) := by
  have hcard : k ≤ Fintype.card (Site d n) := by simpa [Site,Fintype.card_fun] using hk
  have hp (X : Finset (Site d n)) := corrected_legal X hcard
  have hm : (∑ X, sampleLaw μ n X) = 1 := by simpa [avg] using sample_mass (μ:=μ) n
  refine ⟨fun Y => ?_,fun Y hY => ?_,?_,fun i => ?_⟩
  · exact sum_nonneg fun X _ => mul_nonneg (sample_probability n X) ((hp X).1 Y)
  · exact sum_eq_zero fun X _ => mul_eq_zero_of_right _ ((hp X).2.1 Y hY)
  · rw [fixed_avg]
    simp_rw [fun X => (hp X).2.2.1]
    exact sample_mass n
  · rw [fixed_avg]
    simp_rw [fun X => (hp X).2.2.2 i]
    simp only [avg,← sum_mul,hm,one_mul]

theorem deterministic_kernel [IsProbabilityMeasure μ] (hk : k ≤ n^d) (h : Grid d) :
    boxKernel ((k:ℝ)/(n:ℝ)^d) (fixedLaw μ n k) h =
      fullBox (n:=n) μ (fun _ : Unit => 1) (fun _ => k) ((k:ℝ)/(n:ℝ)^d) h := by
  let φ := (k:ℝ)/(n:ℝ)^d
  rw [kernel_displacement (fixed_legal hk) h,fixed_avg]
  simp_rw [corrected_projection]
  rw [avg_project]
  unfold fullBox after
  have hu : weighted (fun _ : Unit => (1:ℝ)) (fun _ => 1) = 1 := by simp [weighted]
  have he (x y : Site d n) := joint_sample μ hu (fun X : Finset (Site d n) =>
    avg (editLaw X k) (fun U => pairMatrix φ (correct X k U) x y))
  apply congrArg (fun D => projectBox D h)
  funext x y
  exact (he x y).symm

#print axioms fixedLaw
#print axioms fixed_avg
#print axioms fixed_legal
#print axioms deterministic_kernel
end Paper1.Closure
end
