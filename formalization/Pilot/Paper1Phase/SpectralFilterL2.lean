import Pilot.Paper1Phase.SpectralFilterOrbit
import Pilot.Paper1Phase.SpectralFilterRoots

/-! Mean square convergence on the spectral side gives an actual real
Hilbert space limit with the prescribed second moment. -/
open Finset Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace Paper1Phase.Spectral
variable {ν : Measure ℂ} {m : ℕ}

theorem lp_sum_ae {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 ν) :
    ∀ᵐ z ∂ν, (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Lp.coeFn_zero ℂ 2 ν
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j),ih] with z ha hb
    rw [ha, Pi.add_apply, hb]

theorem lp_orbit_ae {y : ℕ → Lp ℂ 2 ν} (hy : ∀ i, ∀ᵐ z ∂ν, y i z = z^i) (m n : ℕ) :
    ∀ᵐ z ∂ν, orbitApprox y m n z = inverseApprox m n z := by
  let a := fun k => y (m*k) - y (m*k+1)
  let b := fun r => ∑ k ∈ range r, a k
  have ha (k : ℕ) : ∀ᵐ z ∂ν, a k z = z^(m*k) - z^(m*k+1) := by
    filter_upwards [Lp.coeFn_sub (y (m*k)) (y (m*k+1)),hy (m*k),hy (m*k+1)] with z he h1 h2
    simp only [a,he,Pi.sub_apply,h1,h2]
  have hb (r : ℕ) : ∀ᵐ z ∂ν, b r z = ∑ k ∈ range r, (z^(m*k) - z^(m*k+1)) := by
    filter_upwards [lp_sum_ae (range r) a,ae_all_iff.mpr ha] with z he h
    exact he.trans (Finset.sum_congr rfl fun k _ => h k)
  filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (∑ r ∈ range n, b r),
    lp_sum_ae (range n) b,ae_all_iff.mpr hb] with z he h h'
  rw [← orbit_monomial]
  change ((n : ℝ)⁻¹ • ∑ r ∈ range n, b r) z = _
  rw [he,Pi.smul_apply,h]
  exact congrArg (fun w : ℂ => (n : ℝ)⁻¹ • w) (Finset.sum_congr rfl (fun r _ => h' r))

theorem lp_complex_energy (f : Lp ℂ 2 ν) : ‖f‖^2 = ∫ z, ‖f z‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_self_eq_norm_sq (f z))

theorem inverse_lp_limit [NoAtoms ν] {y : ℕ → Lp ℂ 2 ν}
    (hy : ∀ i, ∀ᵐ z ∂ν, y i z = z^i) (hm : 0 < m) (hz : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hi : Integrable (fun z => ‖(block m z)⁻¹‖ ^ 2) ν) :
    ∃ g : Lp ℂ 2 ν, Tendsto (orbitApprox y m) atTop (𝓝 g) ∧
      ‖g‖^2 = ∫ z, ‖(block m z)⁻¹‖ ^ 2 ∂ν := by
  have hmem : MemLp (fun z => (block m z)⁻¹) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (block_continuous m).measurable.inv.aestronglyMeasurable).mpr hi
  let g := hmem.toLp (fun z => (block m z)⁻¹)
  have hg : ∀ᵐ z ∂ν, g z = (block m z)⁻¹ := hmem.coeFn_toLp
  refine ⟨g,?_,?_⟩
  · have hs : Tendsto (fun n => ‖orbitApprox y m n - g‖^2) atTop (𝓝 0) := by
      apply (spectral_mean_square hz (roots_null ν hm) hi).congr'
      refine Eventually.of_forall fun n => ?_
      change _ = ‖orbitApprox y m n - g‖ ^ 2
      rw [lp_complex_energy]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (orbitApprox y m n) g,lp_orbit_ae hy m n,hg] with z h1 h2 h3
      rw [h1,Pi.sub_apply,h2,h3]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  · rw [lp_complex_energy]
    exact integral_congr_ae (hg.mono fun z he => congrArg (fun w : ℂ => ‖w‖ ^ 2) he)

theorem inverse_random_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NoAtoms ν] {x : ℕ → E} {y : ℕ → Lp ℂ 2 ν}
    (hc : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    (hy : ∀ i, ∀ᵐ z ∂ν, y i z = z^i) (hm : 0 < m) (hz : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (hi : Integrable (fun z => ‖(block m z)⁻¹‖ ^ 2) ν) :
    ∃ f : E, Tendsto (orbitApprox x m) atTop (𝓝 f) ∧
      ‖f‖^2 = ∫ z, ‖(block m z)⁻¹‖ ^ 2 ∂ν := by
  obtain ⟨g,hg,he⟩ := inverse_lp_limit hy hm hz hi
  obtain ⟨f,hf,hn⟩ := lift_inverse_limit hc hg
  exact ⟨f,hf,by rw [hn,he]⟩

#print axioms lp_sum_ae
#print axioms lp_orbit_ae
#print axioms lp_complex_energy
#print axioms inverse_lp_limit
#print axioms inverse_random_limit
end Paper1Phase.Spectral
end
