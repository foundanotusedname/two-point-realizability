import Pilot.Paper1Phase.SpectralFilterCenter
import Pilot.Paper1Phase.InverseFilter

/-! From the spectral covariance of a stationary integer-valued input
with finite inverse energy to a centered real inverse filter. -/
open Finset MeasureTheory Filter Function Paper1Phase.InverseFilter
open scoped InnerProductSpace Topology ENNReal
noncomputable section
namespace Paper1Phase.Spectral
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {m : ℕ} {φ : ℝ}

def koopman (ht : MeasurePreserving T μ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ T ht).toContinuousLinearMap

omit [IsProbabilityMeasure μ] in
theorem koopman_ae (ht : MeasurePreserving T μ μ) (f : Lp ℝ 2 μ) (j : ℕ) :
    (koopman ht ^ j) f =ᵐ[μ] f ∘ T^[j] := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    have he : koopman ht ((koopman ht ^ j) f) =ᵐ[μ] ((koopman ht ^ j) f) ∘ T :=
      Lp.coeFn_compMeasurePreserving _ ht
    filter_upwards [he,ht.quasiMeasurePreserving.ae ih] with ω he' hω
    exact he'.trans hω

omit [IsProbabilityMeasure μ] in
theorem koopman_sum (ht : MeasurePreserving T μ μ) (f : Lp ℝ 2 μ) (m : ℕ) :
    ∀ᵐ ω ∂μ, (∑ j ∈ range m, (koopman ht ^ j) f) ω = ∑ j ∈ range m, f (T^[j] ω) := by
  induction m with
  | zero =>
    rw [range_zero,sum_empty]
    simp only [sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | succ m ih =>
    simp only [sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ j ∈ range m, (koopman ht ^ j) f) ((koopman ht ^ m) f),
      ih,koopman_ae ht f m] with ω he h1 h2
    rw [he,Pi.add_apply,h1,h2,comp_apply]

theorem inverse_from_gram {ν : Measure ℂ} [NoAtoms ν] [IsFiniteMeasure ν]
    (ht : MeasurePreserving T μ μ) {X : Ω → ℤ} (hm : 0 < m) (hφ : 0 < φ) (hφ' : φ < 1)
    {Y : Lp ℝ 2 μ} (hY : ∀ᵐ ω ∂μ, Y ω = (X ω : ℝ) - φ)
    {y : ℕ → Lp ℂ 2 ν} (hy : ∀ i, ∀ᵐ z ∂ν, y i z = z^i)
    (hz : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hc : ∀ i j : ℕ, ⟪(koopman ht ^ i) Y,(koopman ht ^ j) Y⟫_ℝ = ⟪y i,y j⟫_ℝ)
    (hi : Integrable (fun z => ‖(block m z)⁻¹‖ ^ 2) ν) :
    ∃ G : Ω → ℝ, Model μ T G X m φ ∧
      (∫ ω, G ω ^ 2 ∂μ) = ∫ z, ‖(block m z)⁻¹‖ ^ 2 ∂ν := by
  let x := fun i : ℕ => (koopman ht ^ i) Y
  have hx0 : x 0 = Y := by simp [x]
  have hg : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ := hc
  obtain ⟨G,hG,hE⟩ := inverse_random_limit hg hy hm hz hi
  have ha := orbitMean_limit hg hy hm hz
  have hx (i : ℕ) : x i =ᵐ[μ] (x 0) ∘ T^[i] := by
    rw [hx0]
    exact koopman_ae ht Y i
  have hctr := inverse_center ht hx ha hG
  have hstep (i : ℕ) : koopman ht (x i) = x (i+1) := by
    unfold x
    rw [pow_succ',ContinuousLinearMap.mul_apply]
  have hf := (recover_filter hstep hG ha).trans hx0
  have hX : ∀ᵐ ω ∂μ, (∑ j ∈ range m, G (T^[j] ω)) = (X ω : ℝ) - φ := by
    filter_upwards [koopman_sum ht G m,hY] with ω hω hY'
    rw [← hω,hf,hY']
  have hG2 : Integrable (fun ω => G ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq (Lp.memLp G).aestronglyMeasurable).mp (Lp.memLp G)
  refine ⟨G,⟨ht,hm,hφ,hφ',(Lp.stronglyMeasurable G).measurable,
    (Lp.memLp G).integrable (by norm_num),hG2,?_,hX,hctr⟩,?_⟩
  · filter_upwards [hX,ht.quasiMeasurePreserving.ae hX] with ω h1 h2
    exact ⟨X (T ω) - X ω,integer_jump T G X h1 h2⟩
  · rw [← hE,← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by simp [RCLike.inner_apply,pow_two]

#print axioms koopman_ae
#print axioms koopman_sum
#print axioms inverse_from_gram
end Paper1Phase.Spectral
end
