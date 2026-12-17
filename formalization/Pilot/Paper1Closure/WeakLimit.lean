import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-! Weak compactness for probability laws on a compact space. Taking the
same ultrafilter for all test functions allows the limit to retain the
linear relations between observables and their translated versions. -/
open MeasureTheory Filter Topology CompactlySupported CompactlySupportedContinuousMap
noncomputable section
namespace Paper1.Closure
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {I : Type}

theorem bounded_limit (u : Ultrafilter I) (g : I → ℝ) (r : ℝ) (hg : ∀ i, |g i| ≤ r) :
    ∃ x : ℝ, Tendsto g (u : Filter I) (𝓝 x) := by
  have hm : Set.Icc (-r) r ∈ (u.map g : Ultrafilter ℝ) := by
    change ∀ᶠ i in (u : Filter I), g i ∈ Set.Icc (-r) r
    exact Eventually.of_forall fun i => abs_le.mp (hg i)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map g) hm
  exact ⟨x,hx⟩

theorem compact_probability_limit (u : Ultrafilter I) (μ : I → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ f : X → ℝ, Continuous f →
      Tendsto (fun i => ∫ x, f x ∂μ i) (u : Filter I) (𝓝 (∫ x, f x ∂ν)) := by
  have hv (f : C_c(X, ℝ)) : ∃ a : ℝ,
      Tendsto (fun i => ∫ x, f x ∂μ i) (u : Filter I) (𝓝 a) := by
    apply bounded_limit _ _ ‖f.toContinuousMap‖
    intro i
    have hb (x : X) : ‖f x‖ ≤ ‖f.toContinuousMap‖ := f.toContinuousMap.norm_coe_le_norm x
    simpa only [Real.norm_eq_abs,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=μ i) (f:=fun x => f x) (Eventually.of_forall hb)
  choose L hL using hv
  have hi (i : I) (f : C_c(X, ℝ)) : Integrable f (μ i) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (hL (f+g))
      change Tendsto (fun i => ∫ x, f x + g x ∂μ i) _ _
      simp only [integral_add (hi _ f) (hi _ g)]
      exact (hL f).add (hL g)
    map_smul' := by
      intro t f
      change L (t • f) = t * L f
      apply tendsto_nhds_unique (hL (t • f))
      change Tendsto (fun i => ∫ x, t * f x ∂μ i) _ _
      simp only [integral_const_mul]
      exact tendsto_const_nhds.mul (hL f) }
  have hΛ (f : C_c(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ Λ f := by
    apply ge_of_tendsto (hL f)
    exact Eventually.of_forall fun i => integral_nonneg (fun x => hf x)
  let ν := RealRMK.rieszMeasure hΛ
  have hl (f : X → ℝ) (hf : Continuous f) :
      Tendsto (fun i => ∫ x, f x ∂μ i) (u : Filter I) (𝓝 (∫ x, f x ∂ν)) := by
    let F : C_c(X, ℝ) := ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace f⟩
    have he : (∫ x, f x ∂ν) = L F := RealRMK.integral_rieszMeasure hΛ F
    rw [he]
    exact hL F
  refine ⟨ν,⟨?_⟩,hl⟩
  have h1 := hl (fun _ => (1:ℝ)) continuous_const
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,measure_univ,ENNReal.toReal_one] at h1
  have hm : (ν Set.univ).toReal = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hf : ν Set.univ ≠ ⊤ := by
    intro h
    simp [h] at hm
  rw [← ENNReal.ofReal_toReal hf,hm,ENNReal.ofReal_one]

#print axioms bounded_limit
#print axioms compact_probability_limit
end Paper1.Closure
end
