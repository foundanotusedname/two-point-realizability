import Pilot.Paper2Full.LaplaceMoment
import Mathlib.Analysis.SpecificLimits.Basic

/-! The limiting insertion identity forces the Poisson variance. Taking
one right derivative at zero suffices, without a uniqueness theorem for ODEs. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Paper2.Insertion
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {m : Measure E} {X : Ω → ℝ} {f : E → ℝ} {ρ : ℝ}
set_option maxHeartbeats 500000

theorem poisson_variance (hx : Measurable X) (hn : ∀ᵐ z ∂P, 0 ≤ X z)
    (hi : Integrable X P) (hs : Integrable (fun z => X z * X z) P)
    (hf : Measurable f) (hp : ∀ᵐ x ∂m, 0 ≤ f x) (hj : Integrable f m)
    (hk : Integrable (fun x => f x * f x) m) (hm : (∫ z, X z ∂P) = ρ * ∫ x, f x ∂m)
    (h : ∀ t : ℝ, 0 < t → (∫ z, X z * exp (-(t*X z)) ∂P) =
      ρ * (∫ x, f x * exp (-(t*f x)) ∂m) * ∫ z, exp (-(t*X z)) ∂P) :
    (∫ z, X z * X z ∂P) - (∫ z, X z ∂P)^2 = ρ * ∫ x, f x * f x ∂m := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := laplace_quotient hx hn hi hs ht hl
  have h2 := laplace_quotient hf hp hj hk ht hl
  have h3 := laplace_quotient hx hn (integrable_const (1:ℝ))
    (show Integrable (fun z => (1:ℝ)*X z) P by simpa using hi) ht hl
  simp only [one_mul,integral_const,show P.real Set.univ = 1 by simp,one_smul] at h3
  let A := fun n => ∫ z, exp (-(t n * X z)) ∂P
  have h4 : Tendsto A atTop (𝓝 1) := by
    have u := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub (hl.mul h3)
    rw [zero_mul,sub_zero] at u
    apply u.congr'
    filter_upwards with n
    unfold A
    have hn' := ht n
    rw [show ∀ y : ℝ, t n * (y / t n) = y from fun y => by field_simp, sub_sub_cancel]
  have h5 := ((h2.mul h4).const_mul ρ).add (h3.const_mul (∫ z, X z ∂P))
  have h6 := h5.congr' (f₂:=fun n => ((∫ z, X z ∂P) -
      (∫ z, X z * exp (-(t n * X z)) ∂P)) / t n) (by
    filter_upwards with n
    rw [h _ (ht _),hm]
    unfold A
    ring)
  have he := tendsto_nhds_unique h1 h6
  rw [mul_one] at he
  rw [he]
  ring

#print axioms poisson_variance
end Paper2.Insertion
end
