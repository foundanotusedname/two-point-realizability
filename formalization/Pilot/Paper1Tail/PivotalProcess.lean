import Pilot.Paper1Tail.PivotalCompare
import Pilot.Paper1Closure.BinaryBox

/-! Push the iid source forward to a stationary binary law. The count
variance per unit volume tends to zero for the actual law of the output. -/
open MeasureTheory Filter Paper1Full.Resampling Paper1Full.Conservation Paper1.Closure
open scoped Topology
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {d : ℕ} {φ : ℝ}

def sample (φ : ℝ) (ω : Field d) : Paper1.Closure.Field d := fun x => output φ x ω

theorem sample_measurable (φ : ℝ) : Measurable (sample (d:=d) φ) :=
  measurable_pi_lambda _ (output_measurable φ)

theorem sample_shift (φ : ℝ) (b : Grid d) :
    shift b ∘ sample φ = sample φ ∘ shift b := by
  funext ω x
  exact output_shift φ ω x b

theorem sample_value (φ : ℝ) (x : Grid d) (ω : Field d) :
    readAt x (sample φ ω) = value φ x ω := by
  cases h : output φ x ω <;> simp [readAt,sample,h,value,bit]

def law (d : ℕ) (φ : ℝ) := (source d).map (sample φ)

theorem sample_law (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) : BinaryLaw φ (cov φ) (law d φ) := by
  have hm := sample_measurable (d:=d) φ
  unfold law
  refine ⟨isProbabilityMeasure_map hm.aemeasurable,?_,?_,?_⟩
  · intro b
    refine ⟨shift_meas b,?_⟩
    rw [Measure.map_map (shift_meas b) hm,sample_shift,← Measure.map_map hm (shift_meas b),
      (field_shift b).map_eq]
  · intro i
    rw [integral_map hm.aemeasurable (read_continuous i).aestronglyMeasurable]
    simp_rw [sample_value]
    exact output_mean hd hφ i
  · intro i j
    rw [integral_map hm.aemeasurable ((read_continuous i).mul (read_continuous j)).aestronglyMeasurable]
    simp_rw [sample_value]
    unfold cov
    have he := shift_law (siteLaw d) i (fun ω => value φ 0 ω * value φ (j-i) ω)
      ((value_measurable φ 0).mul (value_measurable φ (j-i)))
    simp only [value,← output_shift,add_zero,add_sub_cancel] at he
    exact congrArg (fun x => x - φ^2) he

theorem sample_hyperuniform (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) : Hyperuniform φ (cov (d:=d) φ) :=
  ⟨(cov_hasSum hd hφ).summable,(cov_hasSum hd hφ).tsum_eq,law d φ,sample_law hd hφ⟩

theorem count_limit (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) :
    Tendsto (fun n : ℕ => (∫ ω, (fluctuation φ n ω)^2 ∂law d φ)/(n:ℝ)^d) atTop (𝓝 0) := by
  have hh := cov_hasSum hd hφ
  have hb {n : ℕ} (hn : 0 < n) := fluctuation_bound (sample_law hd hφ) hh.summable hh.tsum_eq hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (loss_limit hh.summable) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using (hb hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (hb hn).2

#print axioms sample_measurable
#print axioms sample_shift
#print axioms sample_value
#print axioms sample_law
#print axioms sample_hyperuniform
#print axioms count_limit
end Paper1Tail.Pivotal
end
