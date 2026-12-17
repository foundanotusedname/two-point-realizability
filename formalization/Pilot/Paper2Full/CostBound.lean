import Pilot.Paper2Full.InsertionCost

/-! The error in the pair density controls the mean absolute insertion error. -/
open MeasureTheory Real Filter
noncomputable section
namespace Paper2.Insertion
set_option maxHeartbeats 1100000
variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
variable {P : Measure Ω} [IsProbabilityMeasure P] {m : Measure D}
variable {H L : Ω → ℝ} {ρ z α δ : ℝ} {v w g : D → ℝ}

theorem log_energy (hr : 0 < ρ) (hz : 0 < z)
    (hl : ∀ᵐ x ∂P, L x = z * exp (-H x)) (hi : Integrable L P) (hj : Integrable H P)
    (hk : Integrable (fun x => L x * H x) P) (hm : (∫ x, L x ∂P) = ρ) :
    Integrable (fun x => (L x-ρ)*log (L x/ρ)) P ∧
      (∫ x, (L x-ρ)*log (L x/ρ) ∂P) = ρ*(∫ x, H x ∂P) - ∫ x, L x * H x ∂P := by
  have he : (fun x => (L x-ρ)*log (L x/ρ)) =ᵐ[P]
      (fun x => (L x-ρ)*(log z-log ρ) + (ρ*H x - L x*H x)) := by
    filter_upwards [hl] with x hx
    rw [hx,log_div (by positivity) hr.ne',log_mul hz.ne' (exp_pos _).ne',log_exp]
    ring
  have h1 : Integrable (fun x => (L x-ρ)*(log z-log ρ)) P :=
    (hi.sub (integrable_const _)).mul_const _
  have h2 : Integrable (fun x => ρ*H x - L x*H x) P := (hj.const_mul _).sub hk
  refine ⟨(h1.add h2).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add h1 h2, integral_mul_const,
    integral_sub hi (integrable_const _), integral_const,hm,integral_sub (hj.const_mul _) hk,
    integral_const_mul]
  simp

theorem uniform_error (hv : Integrable v m) (hvg : Integrable (fun x => v x * g x) m)
    (hvw : Integrable (fun x => v x * w x) m) (ha : 0 < α)
    (hw : 0 ≤ ∫ x, v x * w x ∂m) (hg : ∀ᵐ x ∂m, |g x - (1+α*w x)| ≤ δ) :
    (∫ x, v x ∂m) - (∫ x, v x * g x ∂m) ≤ (∫ x, |v x| ∂m) * δ := by
  have h1 : Integrable (fun x => v x - v x*g x) m := hv.sub hvg
  have h2 : Integrable (fun x => α*(v x*w x)) m := hvw.const_mul α
  have hh : ∀ᵐ x ∂m, v x - v x*g x + α*(v x*w x) ≤ |v x| * δ := by
    filter_upwards [hg] with x hx
    have h := mul_le_mul_of_nonneg_left hx (abs_nonneg (v x))
    rw [← abs_mul] at h
    linarith only [(abs_le.mp h).1]
  have hl := integral_mono_ae (show Integrable
    (fun x => v x - v x*g x + α*(v x*w x)) m from h1.add h2) (hv.abs.mul_const δ) hh
  rw [integral_add h1 h2,integral_const_mul,integral_sub hv hvg,integral_mul_const] at hl
  exact (le_add_of_nonneg_right (mul_nonneg ha.le hw)).trans hl

theorem approximation_cost (hr : 0 < ρ) (hz : 0 < z) (ha : 0 < α)
    (hl : ∀ᵐ x ∂P, L x = z * exp (-H x)) (hi : Integrable L P) (hj : Integrable H P)
    (hk : Integrable (fun x => L x * H x) P) (hm : (∫ x, L x ∂P) = ρ)
    (hv : Integrable v m) (hvg : Integrable (fun x => v x * g x) m)
    (hvw : Integrable (fun x => v x * w x) m)
    (h1 : (∫ x, H x ∂P) = ρ*∫ y, v y ∂m)
    (h2 : (∫ x, L x * H x ∂P) = ρ^2*∫ y, v y*g y ∂m)
    (hw : 0 ≤ ∫ x, v x * w x ∂m) (hg : ∀ᵐ x ∂m, |g x - (1+α*w x)| ≤ δ) :
    let E := ∫ x, (L x-ρ)*log (L x/ρ) ∂P
    0 ≤ E ∧ E ≤ ρ^2*(∫ x, |v x| ∂m)*δ ∧ (∫ x, |L x-ρ| ∂P) ≤ √(ρ*E) := by
  obtain ⟨hd,he⟩ := log_energy hr hz hl hi hj hk hm
  have hp : ∀ᵐ x ∂P, 0 < L x := by filter_upwards [hl] with x hx; rw [hx]; positivity
  have hsq := cost_l1 hr hp hi hm hd
  have h0 := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hsq) hr
  refine ⟨h0,?_,le_sqrt_of_sq_le hsq⟩
  dsimp only
  rw [he,h1,h2]
  linarith only [mul_le_mul_of_nonneg_left (uniform_error hv hvg hvw ha hw hg) (sq_nonneg ρ)]

#print axioms log_energy
#print axioms uniform_error
#print axioms approximation_cost
end Paper2.Insertion
end
