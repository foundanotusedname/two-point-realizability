import Pilot.Paper1Tail.PivotalTail
import Pilot.Paper1Tail.PivotalProcess

/-! Paper 1, Critical tails, first assertion. A single explicit map of
independent uniform labels supplies the field and the stopping radius. -/
open MeasureTheory Filter Paper1Full.Resampling Paper1Full.Conservation Paper1.Closure
open scoped Topology
noncomputable section
namespace Paper1Tail.Pivotal
attribute [local instance] Paper1Phase.FluxReal.uniform_prob

theorem critical_tails {d : ℕ} (hd : 0 < d) {φ : ℝ} (hp : 0 < φ) (hq : φ < 1) :
    IsProbabilityMeasure (siteLaw d) ∧
    Measurable (sample (d:=d) φ) ∧
    (∀ b : Grid d, shift b ∘ sample φ = sample φ ∘ shift b) ∧
    Measurable (radius (d:=d) φ) ∧
    (∀ᵐ ω ∂iid (siteLaw d) (Grid d), ∀ ω', (∀ i ∈ box d (radius φ ω), ω i = ω' i) →
        sample φ ω 0 = sample φ ω' 0 ∧ radius φ ω = radius φ ω') ∧
    BinaryLaw φ (cov φ) ((iid (siteLaw d) (Grid d)).map (sample φ)) ∧
    (∀ x : Grid d, x ≠ 0 → cov φ x ≤ 0) ∧
    Summable (fun x : Grid d => |cov φ x|) ∧ HasSum (cov (d:=d) φ) 0 ∧
    Tendsto (fun n : ℕ => (∫ ω, (fluctuation φ n ω)^2 ∂law d φ)/(n:ℝ)^d) atTop (𝓝 0) ∧
    ∀ t : ℝ, 0 ≤ t → (source d).real {ω | t < (radius φ ω:ℝ)} +
      (∑' x : Grid d, if t < ‖x‖ then |cov φ x| else 0) ≤ 2 * (36:ℝ)^d / (1+t)^d := by
  have hφ := And.intro hp.le hq.le
  have hs := cov_hasSum hd hφ
  refine ⟨inferInstance,sample_measurable φ,sample_shift φ,radius_measurable φ,
    radius_certifies hd hφ,sample_law hd hφ,fun _ h => cov_nonpos hd hφ h,
    hs.summable.abs,hs,count_limit hd hφ,?_⟩
  intro t ht
  refine (add_le_add (radius_tail d hφ ht) (covariance_tail hd hφ ht)).trans_eq ?_
  ring

#print axioms critical_tails
end Paper1Tail.Pivotal
end
