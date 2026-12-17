import Pilot.Paper1Tail.QuartetSpinMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute summability and exact cancellation follow from the size and balance
of the group of the observed site, without any moment bound on its diameter. -/
open MeasureTheory Paper1Full.Resampling Finset Filter Topology
noncomputable section
namespace Paper1Tail.QuartetSpin
set_option maxHeartbeats 1800000
variable {d : ℕ} {Ω : Type} {key : Ω → Grid d → Grid d} {sign : Ω → Grid d → ℝ}
  {x : Grid d} {ω : Ω} {S : Finset (Grid d)}

theorem group_restrict (hm : ∀ y, y ∈ S ↔ key ω x = key ω y) (s : Finset (Grid d)) :
    ∑ y ∈ s, signedPair key sign x y ω = ∑ y ∈ s ∩ S, sign ω x * sign ω y := by
  have he : s ∩ S = s.filter (fun y => key ω x = key ω y) := by ext y; simp [hm]
  rw [he,sum_filter]
  rfl

theorem partial_bound (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hm : ∀ y, y ∈ S ↔ key ω x = key ω y) (hc : S.card ≤ 4) (s : Finset (Grid d)) :
    ‖∑ y ∈ s, signedPair key sign x y ω‖ ≤ 4 := by
  rw [group_restrict hm]
  calc
    _ ≤ ∑ _y ∈ s ∩ S, (1:ℝ) := by
      apply norm_sum_le_of_le
      intro y _
      rcases hs ω x with hx|hx <;> rcases hs ω y with hy|hy <;> norm_num [hx,hy]
    _ = ((s ∩ S).card : ℝ) := by simp
    _ ≤ 4 := by exact_mod_cast (card_le_card (inter_subset_right : s ∩ S ⊆ S)).trans hc

theorem signed_group_sum (hm : ∀ y, y ∈ S ↔ key ω x = key ω y)
    (hz : ∑ y ∈ S, sign ω y = 0) : HasSum (fun y => signedPair key sign x y ω) 0 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop S] with s h
  change (0:ℝ) = ∑ y ∈ s, signedPair key sign x y ω
  rw [group_restrict hm,inter_eq_right.mpr h,← mul_sum,hz,mul_zero]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem balanced_covariance (hk : Measurable key) (hm : Measurable sign)
    (hs : ∀ ω x, sign ω x = 1 ∨ sign ω x = -1)
    (hg : ∀ᵐ ω ∂μ, ∃ S : Finset (Grid d), (∀ y, y ∈ S ↔ key ω x = key ω y) ∧
      S.card ≤ 4 ∧ ∑ y ∈ S, sign ω y = 0) :
    HasSum (fun y => (∫ ω, signedPair key sign x y ω ∂μ) / 4) 0 := by
  let F := fun s : Finset (Grid d) => fun ω => ∑ y ∈ s, signedPair key sign x y ω
  have hi (s : Finset (Grid d)) : Integrable (F s) μ :=
    integrable_finset_sum _ fun y _ => signedPair_integrable μ hk hm hs x y
  have hb (s : Finset (Grid d)) : ∀ᵐ ω ∂μ, ‖F s ω‖ ≤ 4 := by
    filter_upwards [hg] with ω h
    obtain ⟨S,hS,hc,_⟩ := h
    exact partial_bound hs hS hc s
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun s => F s ω) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hg] with ω h
    obtain ⟨S,hS,_,hz⟩ := h
    exact signed_group_sum hS hz
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _ => (0:ℝ))
    (fun _ => (4:ℝ)) (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    (Eventually.of_forall hb) (integrable_const _) ht
  have he (s : Finset (Grid d)) : (∫ ω, F s ω ∂μ) = ∑ y ∈ s, ∫ ω, signedPair key sign x y ω ∂μ :=
    integral_finset_sum _ (fun y _ => signedPair_integrable μ hk hm hs x y)
  simp only [he,integral_zero] at h
  have hall : HasSum (fun y => ∫ ω, signedPair key sign x y ω ∂μ) 0 := h
  simpa only [div_eq_mul_inv,zero_mul] using hall.mul_right (4:ℝ)⁻¹

#print axioms group_restrict
#print axioms partial_bound
#print axioms signed_group_sum
#print axioms balanced_covariance
end Paper1Tail.QuartetSpin
end
