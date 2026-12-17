import Pilot.Paper2Full.GibbsEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

/-! The rare cluster estimate. No pointwise or uniform bound on the random
intensity is required. The probability spaces may vary along the sequence. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Paper2.Rare
set_option maxHeartbeats 900000

def psi (ρ s : ℝ) := s * Real.log (s / ρ) - s + ρ

variable {ρ m z s ε : ℝ}

theorem psi_nonneg (hr : 0 < ρ) (hs : 0 < s) : 0 ≤ psi ρ s := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr hs)
  rw [show ρ / s = (s / ρ)⁻¹ from (inv_div s ρ).symm,Real.log_inv] at h
  have ht := mul_le_mul_of_nonneg_left h hs.le
  rw [mul_sub,inv_div,show s * (ρ / s) = ρ from by field_simp] at ht
  unfold psi
  linarith

theorem log_bound (hr : 0 < ρ) (hs : 0 < s) (hz : 0 ≤ z) (le : s ≤ ρ + z) :
    Real.log (s / ρ) ≤ 2 * Real.sqrt (z / ρ) := by
  have hq := Real.sqrt_nonneg (z / ρ)
  have hsq := Real.sq_sqrt (div_nonneg hz hr.le)
  have hl : s / ρ ≤ (1 + Real.sqrt (z / ρ))^2 := by
    have h := div_le_div_of_nonneg_right le hr.le
    rw [add_div,div_self hr.ne'] at h
    nlinarith
  have h := Real.log_le_log (div_pos hs hr) hl
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.sqrt (z/ρ) by positivity)]

theorem psi_bound (hr : 0 < ρ) (hm : 0 ≤ m) (hs : 0 < s) (hz : 0 ≤ z) (he : 0 < ε)
    (h : s = ρ-m+z) : psi ρ s ≤ m + ε*s^2 + (1/(ρ*ε))*z := by
  have hl := mul_le_mul_of_nonneg_left (log_bound hr hs hz (by linarith)) hs.le
  have hy : 2*s*Real.sqrt (z/ρ) ≤ ε*s^2 + (1/(ρ*ε))*z := by
    apply le_of_mul_le_mul_left _ he
    have eq : ε * (1 / (ρ * ε) * z) = z/ρ := by field_simp; ring
    rw [mul_add,eq]
    nlinarith [sq_nonneg (ε*s-Real.sqrt (z/ρ)),Real.sq_sqrt (div_nonneg hz hr.le)]
  unfold psi
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem expectation (hr : 0 < ρ) (hm : 0 ≤ m) (hsmall : m < ρ) (he : 0 < ε)
    {Z : Ω → ℝ} (hi : Integrable Z P) (hn : ∀ᵐ x ∂P, 0 ≤ Z x) (hmean : (∫ x, Z x ∂P) = m)
    (hsq : Integrable (fun x => (ρ-m+Z x)^2) P) :
    Integrable (fun x => psi ρ (ρ-m+Z x)) P ∧
    (0 ≤ ∫ x, psi ρ (ρ-m+Z x) ∂P) ∧
    (∫ x, psi ρ (ρ-m+Z x) ∂P) ≤ m + ε * (∫ x, (ρ-m+Z x)^2 ∂P) + (1/(ρ*ε))*m := by
  let L := fun x => ρ-m+Z x
  let B := fun x => m + ε * (L x)^2 + (1/(ρ*ε))*Z x
  have hL : AEMeasurable L P := aemeasurable_const.add hi.aemeasurable
  have hψ : AEMeasurable (fun x => psi ρ (L x)) P :=
    ((hL.mul (hL.div_const ρ).log).sub hL).add_const _
  have hb : Integrable B P := ((integrable_const _).add (hsq.const_mul ε)).add
    (hi.const_mul (1/(ρ*ε)))
  have hp : ∀ᵐ x ∂P, 0 ≤ psi ρ (L x) ∧ psi ρ (L x) ≤ B x := by
    filter_upwards [hn] with x hx
    have h : 0 < L x := add_pos_of_pos_of_nonneg (sub_pos.mpr hsmall) hx
    exact ⟨psi_nonneg hr h,psi_bound hr hm h hx he rfl⟩
  have hInt : Integrable (fun x => psi ρ (L x)) P := by
    refine hb.mono' hψ.aestronglyMeasurable ?_
    filter_upwards [hp] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨hInt,integral_nonneg_of_ae (hp.mono fun _ hx => hx.1),?_⟩
  apply (integral_mono_ae hInt hb (hp.mono fun _ hx => hx.2)).trans
  dsimp only [B,L]
  have hA : Integrable (fun x => m + ε * (ρ-m+Z x)^2) P :=
    (integrable_const m).add (hsq.const_mul ε)
  rw [integral_add hA (hi.const_mul (1/(ρ*ε))),
    integral_add (integrable_const m) (hsq.const_mul ε),integral_const_mul,integral_const_mul,
    hmean,integral_const]
  simp

/-- Sending the extra intensity to zero on arbitrary sample spaces. -/
theorem vanishing {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, X n → ℝ) (a : ℕ → ℝ) (hr : 0 < ρ) (ha : Tendsto a atTop (𝓝 0))
    (hi : ∀ n, Integrable (Z n) (μ n)) (hn : ∀ n, ∀ᵐ x ∂μ n, 0 ≤ Z n x)
    (hmean : ∀ n, (∫ x, Z n x ∂μ n) = a n)
    (hsq : ∀ n, Integrable (fun x => (ρ-a n+Z n x)^2) (μ n))
    {K : ℝ} (hK : 0 < K) (hb : ∀ n, (∫ x, (ρ-a n+Z n x)^2 ∂μ n) ≤ K) :
    Tendsto (fun n => ∫ x, psi ρ (ρ-a n+Z n x) ∂μ n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let η := δ/(2*K)
  have he : 0 < η := by unfold η; positivity
  have heq : η*K = δ/2 := by unfold η; field_simp; ring
  have hlim : Tendsto (fun n => a n + 1 / (ρ*η) * a n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ha.add (ha.const_mul (1 / (ρ*η)))
  filter_upwards [ha.eventually (gt_mem_nhds hr), hlim.eventually (gt_mem_nhds (half_pos hδ))]
    with n h1 h2
  have hm : 0 ≤ a n := by rw [← hmean n]; exact integral_nonneg_of_ae (hn n)
  obtain ⟨_,h0,h3⟩ := expectation hr hm h1 he (hi n) (hn n) (hmean n) (hsq n)
  change a n + 1 / (ρ*η) * a n < δ/2 at h2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  linarith only [h2,h3,heq,mul_le_mul_of_nonneg_left (hb n) he.le]

#print axioms vanishing
#print axioms psi
#print axioms psi_nonneg
#print axioms log_bound
#print axioms psi_bound
#print axioms expectation
end Paper2.Rare
end
