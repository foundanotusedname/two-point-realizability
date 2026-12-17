import Pilot.Paper1Phase.SpectralFilterAverages
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-! Vanishing of the projection to the invariant sigma field. First test the
shift orbit of the centered input against an invariant event. All such
integrals vanish by the Cesàro limit, hence so do those of the inverse. -/
open Finset MeasureTheory Filter Function
open scoped InnerProductSpace Topology ENNReal
noncomputable section
namespace Paper1Phase.Spectral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {m : ℕ}

theorem invariant_integral {s : Set Ω} (hs : MeasurableSet s)
    (ht : MeasurePreserving T μ μ) (hinv : T ⁻¹' s = s) (f : Lp ℝ 2 μ) :
    (∫ ω in s, f (T ω) ∂μ) = ∫ ω in s, f ω ∂μ := by
  have hi : Integrable (fun ω => f ω) μ := (Lp.memLp f).integrable (by norm_num)
  have hI : AEStronglyMeasurable (s.indicator fun ω => f ω) (μ.map T) := by
    rw [ht.map_eq]
    exact (hi.indicator hs).aestronglyMeasurable
  rw [← integral_indicator hs,← integral_indicator hs]
  have he : s.indicator (fun ω => f (T ω)) = (fun ω => (s.indicator fun a => f a) (T ω)) := by
    funext ω
    have hmem : T ω ∈ s ↔ ω ∈ s := by
      change ω ∈ T ⁻¹' s ↔ ω ∈ s
      rw [hinv]
    by_cases ho : ω ∈ s
    · rw [Set.indicator_of_mem ho,Set.indicator_of_mem (hmem.mpr ho)]
    · rw [Set.indicator_of_not_mem ho,Set.indicator_of_not_mem (mt hmem.mp ho)]
  rw [he,← integral_map ht.measurable.aemeasurable hI,ht.map_eq]

theorem invariant_inner_zero_base (ht : MeasurePreserving T μ μ)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.invariants (T^[m])] s)
    {x : ℕ → Lp ℝ 2 μ} (hx : ∀ i, x i =ᵐ[μ] (x 0) ∘ T^[i])
    (hlim : Tendsto (orbitMean x m) atTop (𝓝 0)) :
    ⟪indicatorConstLp 2 hs.1 (measure_ne_top μ s) (1 : ℝ), x 0⟫_ℝ = 0 := by
  let a := indicatorConstLp 2 hs.1 (measure_ne_top μ s) (1 : ℝ)
  have he (k : ℕ) : ⟪a,x (m*k)⟫_ℝ = ⟪a,x 0⟫_ℝ := by
    have hi := MeasurableSpace.le_invariants_iterate (T^[m]) k s hs
    unfold a
    rw [L2.inner_indicatorConstLp_one,L2.inner_indicatorConstLp_one]
    apply (integral_congr_ae (ae_restrict_of_ae (hx (m*k)))).trans
    rw [Function.iterate_mul]
    exact invariant_integral hs.1 ((ht.iterate m).iterate k) hi.2 (x 0)
  have he0 : ⟪a,x 0⟫_ℝ = 0 := by
    have h : Tendsto (fun n => ⟪a,orbitMean x m n⟫_ℝ) atTop (𝓝 ⟪a,(0 : Lp ℝ 2 μ)⟫_ℝ) :=
      Filter.Tendsto.inner tendsto_const_nhds hlim
    rw [inner_zero_right] at h
    refine tendsto_nhds_unique (show Tendsto (fun _ : ℕ => ⟪a,x 0⟫_ℝ) atTop (𝓝 ⟪a,x 0⟫_ℝ) from tendsto_const_nhds) ?_
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [orbitMean,real_inner_smul_right,inner_sum]
    simp_rw [he]
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]
  exact he0

theorem inverse_center (ht : MeasurePreserving T μ μ)
    {x : ℕ → Lp ℝ 2 μ} (hx : ∀ i, x i =ᵐ[μ] (x 0) ∘ T^[i])
    (hlim : Tendsto (orbitMean x m) atTop (𝓝 0))
    {f : Lp ℝ 2 μ} (hf : Tendsto (orbitApprox x m) atTop (𝓝 f)) :
    μ[⇑f | MeasurableSpace.invariants (T^[m])] =ᵐ[μ] 0 := by
  have hi : Integrable (fun ω => f ω) μ := (Lp.memLp f).integrable (by norm_num)
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le _) hi
    (fun _ _ _ => integrable_zero _ _ _) ?_ aestronglyMeasurable_zero
  intro s hs _
  let a := indicatorConstLp 2 hs.1 (measure_ne_top μ s) (1 : ℝ)
  have hz (j : ℕ) : ⟪a,x j⟫_ℝ = 0 := by
    let U : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ (T^[j]) (ht.iterate j)
    let y := fun i => U (x i)
    have hy (i : ℕ) : y i =ᵐ[μ] (y 0) ∘ T^[i] := by
      have h1 : y i =ᵐ[μ] (x i) ∘ T^[j] := Lp.coeFn_compMeasurePreserving _ (ht.iterate j)
      have h2 : y 0 =ᵐ[μ] (x 0) ∘ T^[j] := Lp.coeFn_compMeasurePreserving _ (ht.iterate j)
      filter_upwards [h1,(ht.iterate j).quasiMeasurePreserving.ae (hx i),
        (ht.iterate i).quasiMeasurePreserving.ae h2] with ω ha hb hc
      simp only [comp_apply] at ha hb hc ⊢
      rw [ha,hb,hc,← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    have hm : Tendsto (orbitMean y m) atTop (𝓝 0) := by
      have h := (U.continuous.tendsto 0).comp hlim
      rw [map_zero] at h
      simpa only [comp_def,orbitMean,map_smul,map_sum] using h
    have eq : x j = y 0 := Lp.ext ((hx j).trans (Lp.coeFn_compMeasurePreserving _ (ht.iterate j)).symm)
    rw [eq]
    exact invariant_inner_zero_base ht hs hy hm
  have h : Tendsto (fun n => ⟪a,orbitApprox x m n⟫_ℝ) atTop (𝓝 ⟪a,f⟫_ℝ) :=
    Filter.Tendsto.inner tendsto_const_nhds hf
  simp only [Pi.zero_apply,integral_zero]
  rw [← L2.inner_indicatorConstLp_one hs.1 (measure_ne_top μ s) f]
  apply tendsto_nhds_unique _ h
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun n => ?_
  change (0 : ℝ) = ⟪a,orbitApprox x m n⟫_ℝ
  simp [orbitApprox,real_inner_smul_right,inner_sum,inner_sub_right,hz]

#print axioms invariant_integral
#print axioms invariant_inner_zero_base
#print axioms inverse_center
end Paper1Phase.Spectral
end
