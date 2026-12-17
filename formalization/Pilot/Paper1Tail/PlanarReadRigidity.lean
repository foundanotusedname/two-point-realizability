import Pilot.Paper1Tail.QuartetTailRealization
import Pilot.Paper1Closure.RigidityRecovery
import Mathlib.MeasureTheory.Function.Floor

/-! The stationary law induced by a critical factor realizes the specified
moments. For every other stationary binary realization in dimension two,
the actual integer count in any finite set is an exterior observable. -/
open MeasureTheory Finset Paper1Full.Resampling Paper1Full.Conservation
open Paper1.Boxes Paper1.Boxes.Mixed Paper1.Closure Paper1.Closure.Rigidity
noncomputable section
namespace Paper1Tail
variable {d : ℕ} {φ : ℝ} {C : Grid d → ℝ}

theorem CriticalFactor.hyperuniform (h : CriticalFactor φ C) : Hyperuniform φ C := by
  obtain ⟨_,hz,A,m,ν,hν,Y,_,_,hY,_,_,hs,_,_,_,hm,hc⟩ := h
  have hy : Measurable (process Y) := measurable_pi_lambda _ fun i => hY.comp (shift_meas i)
  refine ⟨hz.summable,hz.tsum_eq,(iid ν (Grid d)).map (process Y),
    isProbabilityMeasure_map hy.aemeasurable,hs,?_,?_⟩
  · intro i
    rw [integral_map hy.aemeasurable (read_continuous i).aestronglyMeasurable]
    exact (shift_law ν i _ (bit_meas hY)).trans hm
  · intro i j
    rw [integral_map hy.aemeasurable ((read_continuous i).mul (read_continuous j)).aestronglyMeasurable]
    change (∫ z, realBit Y (shift i z) * realBit Y (shift j z) ∂iid ν (Grid d)) - φ^2 = C (j-i)
    rw [corr_shift ν _ _ (bit_meas hY) (bit_meas hY),← hc,kernel]

theorem CriticalFactor.planar_rigidity {K : Grid 2 → ℝ} (h : CriticalFactor φ K)
    {μ : Measure (Paper1.Closure.Field 2)} (hμ : BinaryLaw φ K μ) (A : Finset (Grid 2)) :
    ∃ f : Exterior A → ℕ, Measurable f ∧
      ∀ᵐ ω ∂μ, f (fun x => ω x.val) = (A.filter (fun x => ω x = true)).card := by
  obtain ⟨f,hf,he⟩ := number_rigid hμ h.1 h.2.1.tsum_eq A
  refine ⟨fun z => ⌊f z⌋₊,hf.nat_floor,?_⟩
  filter_upwards [he] with ω hω
  have hc : (∑ x ∈ A, readAt x ω) = ((A.filter (fun x => ω x = true)).card:ℝ) := by
    rw [← sum_boole]
    rfl
  rw [hω,hc,Nat.floor_natCast]

#print axioms CriticalFactor.hyperuniform
#print axioms CriticalFactor.planar_rigidity
end Paper1Tail
end
