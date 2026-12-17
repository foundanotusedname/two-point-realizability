import Pilot.Paper2Full.GibbsEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Paper 2, eq:cost. A quantitative estimate for the insertion density. -/
open MeasureTheory Set Real Filter
noncomputable section
namespace Paper2.Insertion
set_option maxHeartbeats 1000000
variable {s t ρ : ℝ}

theorem log_lower (ht : 0 < t) (hst : t ≤ s) :
    2*(s-t)/(s+t) ≤ Real.log s - Real.log t := by
  let f (x : ℝ) := Real.log x - 2*(x-t)/(x+t)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (x⁻¹ - 4*t/(x+t)^2) x := by
    have hu := (hasDerivAt_id' x).sub_const t
    have hv := (hasDerivAt_id' x).add_const t
    have hh := (Real.hasDerivAt_log hx.ne').sub ((hu.const_mul 2).div hv (by dsimp; positivity))
    convert hh using 1
    ring
  have hmon : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h : 0 < x := interior_subset hx
      rw [(hd x h).deriv,sub_nonneg,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ h]
      nlinarith [sq_nonneg (x-t)]
  have he := hmon (show t ∈ Ioi 0 from ht) (show s ∈ Ioi 0 from ht.trans_le hst) hst
  simp only [f,sub_self,mul_zero,zero_div,sub_zero] at he
  linarith

theorem log_coercive (hs : 0 < s) (ht : 0 < t) :
    2*(s-t)^2 ≤ ((s-t)*Real.log (s/t))*(s+t) := by
  rw [Real.log_div hs.ne' ht.ne']
  rcases le_total t s with h|h
  · have hl := (div_le_iff₀ (add_pos hs ht)).mp (log_lower ht h)
    nlinarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]
  · have hl := (div_le_iff₀ (add_pos ht hs)).mp (log_lower hs h)
    nlinarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]

theorem insertion_square (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    2*a*|s-t| ≤ (s-t)*Real.log (s/t) + a^2/2*(s+t) := by
  apply le_of_mul_le_mul_right _ (add_pos hs ht)
  have he := sq_nonneg (2*|s-t| - a*(s+t))
  have hh := sq_abs (s-t)
  nlinarith only [he,hh,log_coercive hs ht]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem cost_l1 {L : Ω → ℝ} (hr : 0 < ρ) (hp : ∀ᵐ z ∂P, 0 < L z)
    (hi : Integrable L P) (hm : (∫ z, L z ∂P) = ρ)
    (hd : Integrable (fun z => (L z-ρ)*Real.log (L z/ρ)) P) :
    (∫ z, |L z-ρ| ∂P)^2 ≤ ρ * ∫ z, (L z-ρ)*Real.log (L z/ρ) ∂P := by
  let m := ∫ z, |L z-ρ| ∂P
  let a := m/ρ
  have h1 : Integrable (fun z => |L z-ρ|) P := (hi.sub (integrable_const ρ)).abs
  have h2 : Integrable (fun z => L z+ρ) P := hi.add (integrable_const _)
  have h3 : Integrable (fun z => a^2/2*(L z+ρ)) P := h2.const_mul _
  have hle := integral_mono_ae (h1.const_mul (2*a)) (show Integrable
    (fun z => (L z-ρ)*Real.log (L z/ρ) + a^2/2*(L z+ρ)) P from hd.add h3)
    (hp.mono fun z hz => insertion_square hz hr a)
  rw [integral_const_mul,integral_add hd h3,integral_const_mul,
    integral_add hi (integrable_const ρ),hm,integral_const] at hle
  simp only [show P.real Set.univ = 1 by simp,one_smul] at hle
  have ha : a*ρ = m := div_mul_cancel₀ _ hr.ne'
  change 2*a*m ≤ _ at hle
  change m^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hle hr.le,congrArg (fun u : ℝ => u^2) ha,
    congrArg (fun u : ℝ => u*m) ha]

#print axioms log_lower
#print axioms log_coercive
#print axioms insertion_square
#print axioms cost_l1
end Paper2.Insertion
end
