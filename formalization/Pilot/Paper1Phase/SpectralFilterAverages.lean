import Pilot.Paper1Phase.SpectralFilterL2

/-! Recovery of the block sum. The norm of the missing term is exactly
that of the Cesàro polynomial on the spectral side. -/
open Finset MeasureTheory Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace Paper1Phase.Spectral
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def orbitMean (x : ℕ → E) (m n : ℕ) := (n : ℝ)⁻¹ • ∑ j ∈ range n, x (m*j)

theorem graph_mean (x : ℕ → E) (y : ℕ → F) (m n : ℕ) :
    (orbitMean x m n,orbitMean y m n) ∈ graphSpan x y := by
  let H := graphSpan x y
  have expand (a : E × F) (ha : a ∈ H) : (a.1,a.2) ∈ H := ha
  have ha : (n : ℝ)⁻¹ • (∑ j ∈ range n, (x (m*j),y (m*j))) ∈ H := by
    apply H.smul_mem
    exact H.sum_mem fun j _ => orbit_mem x y _
  have hx := expand _ ha
  simpa only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sum,Prod.snd_sum] using hx

theorem orbitMean_limit {ν : Measure ℂ} [NoAtoms ν] [IsFiniteMeasure ν]
    {x : ℕ → E} {y : ℕ → Lp ℂ 2 ν} (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    (hy : ∀ i, ∀ᵐ z ∂ν, y i z = z^i) {m : ℕ} (hm : 0 < m) (hz : ∀ᵐ z ∂ν, ‖z‖ = 1) :
    Tendsto (orbitMean x m) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ‖orbitMean x m n‖^2) atTop (𝓝 0) := by
    apply (cesaro_energy_zero hm hz).congr'
    refine Eventually.of_forall fun n => ?_
    have hn : ‖orbitMean x m n‖ = ‖orbitMean y m n‖ := graph_norm h (graph_mean x y m n)
    change _ = ‖orbitMean x m n‖^2
    rw [hn,lp_complex_energy]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (∑ j ∈ range n, y (m*j)),
      lp_sum_ae (range n) (fun j => y (m*j)),ae_all_iff.mpr hy] with z h1 h2 h3
    have he : (∑ j ∈ range n, y (m*j)) z = ∑ j ∈ range n, (z^m)^j := by
      exact h2.trans (sum_congr rfl fun j _ => (h3 _).trans (pow_mul z m j))
    rw [orbitMean,h1,Pi.smul_apply,he,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_natCast,average,div_eq_mul_inv,mul_comm]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

omit [InnerProductSpace ℝ E] in
theorem sum_orbit_diff (x : ℕ → E) (m k : ℕ) :
    (∑ j ∈ range m, (x (m*k+j) - x (m*k+1+j))) = x (m*k) - x (m*(k+1)) := by
  simp_rw [show ∀ j : ℕ, m*k+1+j = m*k+(j+1) from fun j => by omega]
  rw [Nat.mul_succ]
  exact sum_range_sub' (fun j => x (m*k+j)) m

theorem sum_orbit_filter {U : E →L[ℝ] E} {x : ℕ → E} (hx : ∀ i, U (x i) = x (i+1))
    (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range m, (U ^ j) (orbitApprox x m n)) = x 0 - orbitMean x m n := by
  have hj (j i : ℕ) : (U ^ j) (x i) = x (i+j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',ContinuousLinearMap.mul_apply,ih,hx,Nat.add_assoc]
  have hs (r : ℕ) : (∑ j ∈ range m, ∑ k ∈ range r,
      (x (m*k+j) - x (m*k+1+j))) = x 0 - x (m*r) := by
    rw [sum_comm]
    simp_rw [sum_orbit_diff]
    simpa using sum_range_sub' (fun k => x (m*k)) r
  unfold orbitApprox orbitMean
  simp only [map_smul,map_sum,map_sub,hj]
  rw [← Finset.smul_sum,Finset.sum_comm]
  simp_rw [hs]
  rw [sum_sub_distrib,sum_const,card_range,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem recover_filter {U : E →L[ℝ] E} {x : ℕ → E} (hx : ∀ i, U (x i) = x (i+1))
    {m : ℕ} {f : E} (hf : Tendsto (orbitApprox x m) atTop (𝓝 f))
    (ha : Tendsto (orbitMean x m) atTop (𝓝 0)) :
    (∑ j ∈ range m, (U ^ j) f) = x 0 := by
  have he := tendsto_finset_sum (range m) (fun j _ => ((U ^ j).continuous.tendsto f).comp hf)
  have hlim := (tendsto_const_nhds (x:=x 0)).sub ha
  rw [sub_zero] at hlim
  apply tendsto_nhds_unique he
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (sum_orbit_filter hx m hn).symm

#print axioms graph_mean
#print axioms orbitMean_limit
#print axioms sum_orbit_diff
#print axioms sum_orbit_filter
#print axioms recover_filter
end Paper1Phase.Spectral
end
