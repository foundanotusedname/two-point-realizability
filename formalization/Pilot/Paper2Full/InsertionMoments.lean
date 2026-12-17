import Pilot.Paper2Full.InsertionTest

/-! From the insertion moment identities, pointwise in the insertion site,
to the uniform error bound used against continuous compact tests. -/
open MeasureTheory Real Filter
noncomputable section
namespace Paper2.Insertion
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : Measure E} {X : Ω → ℝ} {L H : E → Ω → ℝ}
    {ρ δ t α z : ℝ} {v f g w : E → ℝ}
set_option maxHeartbeats 800000

theorem insertion_moment_error (ht : 0 < t) (hr : 0 < ρ) (ha : 0 < α) (hz : 0 < z)
    (hx : Measurable X) (hn : ∀ᵐ y ∂P, 0 ≤ X y)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f m)
    (hl : Measurable (Function.uncurry L)) (hv : Integrable v m)
    (hvg : Integrable (fun x => v x * g x) m) (hvw : Integrable (fun x => v x * w x) m)
    (hw : 0 ≤ ∫ x, v x * w x ∂m) (hg : ∀ᵐ x ∂m, |g x - (1+α*w x)| ≤ δ)
    (hins : ∀ᵐ x ∂m, (∀ᵐ y ∂P, L x y = z * exp (-H x y)) ∧ Integrable (L x) P ∧
      Integrable (H x) P ∧ Integrable (fun y => L x y * H x y) P ∧
      (∫ y, L x y ∂P) = ρ ∧ (∫ y, H x y ∂P) = ρ * (∫ u, v u ∂m) ∧
      (∫ y, L x y * H x y ∂P) = ρ^2 * (∫ u, v u * g u ∂m))
    (hgnz : (∫ y, X y * exp (-(t*X y)) ∂P) =
      ∫ x, f x * exp (-(t*f x)) * (∫ y, exp (-(t*X y)) * L x y ∂P) ∂m) :
    |(∫ y, X y * exp (-(t*X y)) ∂P) - ρ * (∫ x, f x * exp (-(t*f x)) ∂m) *
      (∫ y, exp (-(t*X y)) ∂P)| ≤ (∫ x, f x ∂m) * √(ρ^3) * √((∫ x, |v x| ∂m)*δ) := by
  refine tilted_error ht hr hx hn hf hp hi hl (hins.mono fun _ h => h.2.1) ?_ hgnz
  filter_upwards [hins] with x h
  obtain ⟨he,hL,hH,hLH,h0,h1,h2⟩ := h
  obtain ⟨_,hb,hc⟩ := approximation_cost hr hz ha he hL hH hLH h0 hv hvg hvw h1 h2 hw hg
  exact hc.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hr.le))

#print axioms insertion_moment_error
end Paper2.Insertion
end
