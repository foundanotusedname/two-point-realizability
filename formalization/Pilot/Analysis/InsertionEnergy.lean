import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open Real MeasureTheory Filter
noncomputable section
namespace Paper2.Insertion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Strict monotonicity forces an a.e. constant insertion rate at zero covariance. -/
theorem strict_log_covariance {L : Ω → ℝ} {ρ : ℝ}
    (hp : 0 < ρ) (hl : ∀ᵐ x ∂μ, 0 < L x)
    (hi : Integrable L μ) (hj : Integrable (fun x => log (L x)) μ)
    (hk : Integrable (fun x => L x * log (L x)) μ)
    (hm : (∫ x, L x ∂μ) = ρ)
    (hne : ¬ L =ᵐ[μ] (fun _ => ρ)) :
    ρ * (∫ x, log (L x) ∂μ) < ∫ x, L x * log (L x) ∂μ := by
  let g := fun x => (L x - ρ) * (log (L x) - log ρ)
  have hge : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hl] with x hx
    rcases le_total ρ (L x) with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hp h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log hx h))
  have hg : g = fun x => (L x * log (L x) - ρ * log (L x)) - (L x - ρ)*log ρ :=
    funext fun x => by dsimp [g]; ring
  have ha := hj.const_mul ρ
  have hb := hi.sub (integrable_const ρ)
  have hgi : Integrable g μ := by rw [hg]; exact (hk.sub ha).sub (hb.mul_const _)
  have hpos : 0 < ∫ x, g x ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hge) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hge hgi).mp he.symm
    apply hne
    filter_upwards [hl,hz] with x hx heq
    change (L x - ρ) * (log (L x) - log ρ) = 0 at heq
    rcases mul_eq_zero.mp heq with h|h
    · exact sub_eq_zero.mp h
    · exact Real.log_injOn_pos hx hp (sub_eq_zero.mp h)
  have ha' : Integrable (fun x => L x * log (L x) - ρ * log (L x)) μ := hk.sub ha
  have hb' : Integrable (fun x => (L x - ρ)*log ρ) μ := hb.mul_const _
  rw [hg, integral_sub ha' hb', integral_sub hk ha,
    integral_const_mul, integral_mul_const, integral_sub hi (integrable_const _), hm,
    integral_const, show μ.real Set.univ = 1 by simp, one_smul, sub_self, zero_mul, sub_zero] at hpos
  exact sub_pos.mp hpos

/-- GNZ moment equations for a test W and an insertion energy H.
The excess weighted pair density forces a strictly negative test energy. -/
theorem negative_energy {L H W : Ω → ℝ} {ρ α z w₁ w₂ v₁ vw : ℝ}
    (hp : 0 < ρ) (hα : 0 < α) (hz : 0 < z) (hw : 0 < w₂)
    (hl : ∀ᵐ x ∂μ, L x = z * exp (-H x))
    (hi : Integrable L μ) (hj : Integrable H μ)
    (hk : Integrable (fun x => L x * H x) μ)
    (hm : (∫ x, L x ∂μ) = ρ)
    (hw₁ : (∫ x, W x ∂μ) = ρ*w₁)
    (hv₁ : (∫ x, H x ∂μ) = ρ*v₁)
    (hwg : (∫ x, L x * W x ∂μ) = ρ^2*(w₁ + α*w₂))
    (hvg : (∫ x, L x * H x ∂μ) = ρ^2*(v₁ + α*vw)) : vw < 0 := by
  have hne : ¬ L =ᵐ[μ] (fun _ => ρ) := by
    intro h
    have he : (∫ x, L x * W x ∂μ) = ∫ x, ρ * W x ∂μ :=
      integral_congr_ae (h.mul (Filter.EventuallyEq.rfl : W =ᵐ[μ] W))
    rw [hwg, integral_const_mul, hw₁] at he
    nlinarith only [he, show 0 < ρ^2*α*w₂ by positivity]
  have hpos : ∀ᵐ x ∂μ, 0 < L x := by filter_upwards [hl] with x h; rw [h]; positivity
  have hlog : (fun x => log (L x)) =ᵐ[μ] fun x => log z - H x := by
    filter_upwards [hl] with x h
    simp [h, log_mul hz.ne' (exp_pos _).ne', sub_eq_add_neg]
  have hlog' : (fun x => L x * log (L x)) =ᵐ[μ] fun x => L x * log z - L x * H x := by
    filter_upwards [hlog] with x h
    change log (L x) = _ at h
    simp only [h,mul_sub]
  have hi' := (integrable_const (μ := μ) (log z)).sub hj
  have hk' := (hi.mul_const (log z)).sub hk
  have h := strict_log_covariance hp hpos hi (hi'.congr hlog.symm) (hk'.congr hlog'.symm) hm hne
  rw [integral_congr_ae hlog, integral_congr_ae hlog',
      integral_sub (integrable_const _) hj, integral_sub (hi.mul_const _) hk,
      integral_const,show μ.real Set.univ = 1 by simp,one_smul,integral_mul_const,hm,hv₁,hvg] at h
  by_contra! hnon
  nlinarith only [h,show 0 ≤ ρ^2 * α * vw by positivity]

/-- The Jensen lower bound on the n-particle contribution. -/
def term (a E D : ℝ) (n : ℕ) :=
  a^n / n.factorial * exp (-(n:ℝ)*(n-1)/2 * E - n*D)

theorem partition_diverges {a E D : ℝ} (ha : 0 < a) (he : E < 0) :
    ¬ Summable (term a E D) := by
  intro hs
  have hpos (n : ℕ) : 0 < term a E D n := by unfold term; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (4 / (a * (E/4)^2))
  have hd : 0 < a*(E/4)^2 := mul_pos ha (sq_pos_of_ne_zero (by linarith))
  obtain ⟨M,hM⟩ := exists_nat_gt (2*(|D|+1)/(-E))
  have hneg := neg_pos.mpr he
  have hr (n : ℕ) (hn : N+M+1 ≤ n) : term a E D n ≤ term a E D (n+1) := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : 4 < (n:ℝ) * (a*(E/4)^2) :=
      (div_lt_iff₀ hd).mp (lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega)))
    have h3 : 2*(|D|+1) < (n:ℝ)*(-E) :=
      (div_lt_iff₀ hneg).mp (lt_of_lt_of_le hM (by exact_mod_cast (show M ≤ n by omega)))
    have h4 : 0 ≤ -(n:ℝ)*E/4 := by nlinarith [abs_nonneg D]
    have h5 : -(n:ℝ)*E/4 ≤ exp ((-(n:ℝ)*E-D)/2) := by
      linarith [add_one_le_exp ((-(n:ℝ)*E-D)/2), le_abs_self D]
    have ha' : (n:ℝ)+1 ≤ a*exp (-(n:ℝ)*E-D) := by
      rw [show -(n:ℝ)*E-D = (-(n:ℝ)*E-D)/2 + (-(n:ℝ)*E-D)/2 by ring, exp_add]
      nlinarith only [h1,mul_le_mul_of_nonneg_left (mul_self_le_mul_self h4 h5) ha.le,
        mul_lt_mul_of_pos_left h2 (by linarith : 0 < (n:ℝ))]
    have ht : term a E D (n+1) = term a E D n * (a*exp (-(n:ℝ)*E-D)/((n:ℝ)+1)) := by
      unfold term
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      rw [show -((n:ℝ)+1)*(n+1-1)/2*E-(n+1)*D =
        (-(n:ℝ)*(n-1)/2*E - n*D) + (-(n:ℝ)*E-D) by ring, exp_add]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [ht]
    exact le_mul_of_one_le_right (hpos n).le ((one_le_div (by positivity)).mpr ha')
  obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (N+M+1)).and
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (hpos (N+M+1))))).exists
  revert hlt
  suffices term a E D (N+M+1) ≤ term a E D n from not_lt.mpr this
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (hr n hn)

/-- Any summable sequence of partition contributions must violate the Jensen lower bound
if the test energy is strictly negative. -/
theorem no_normalization {a E D : ℝ} (ha : 0 < a) (he : E < 0)
    (Z : ℕ → ℝ) (hz : ∀ n, term a E D n ≤ Z n) : ¬ Summable Z := by
  intro h
  apply partition_diverges (D := D) ha he
  exact Summable.of_nonneg_of_le (fun n => by unfold term; positivity) hz h

#print axioms no_normalization
#print axioms strict_log_covariance
#print axioms negative_energy
#print axioms partition_diverges
end Paper2.Insertion
