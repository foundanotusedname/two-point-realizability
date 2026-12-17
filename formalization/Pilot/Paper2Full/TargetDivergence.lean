import Pilot.Paper2Full.ExcessVariance
import Pilot.Paper2Full.LaplaceDivergence

/-! Weak convergence need only be used against bounded continuous functions
of compactly supported observables. The tilted count is bounded for t > 0. -/
open MeasureTheory Set Filter Real Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped Topology
noncomputable section
namespace Paper2.Insertion
set_option maxHeartbeats 950000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k : Space d → ℝ}

theorem damped_bounded {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    |x * exp (-(t*x))| ≤ 1/t := by
  rw [abs_of_nonneg (mul_nonneg hx (exp_pos _).le),le_div_iff₀ ht,exp_neg,← div_eq_mul_inv,
    div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  nlinarith only [add_one_le_exp (t*x)]

theorem target_divergence (hr : 0 < ρ) (ha : 0 < α) (hs : Continuous k)
    (hc : HasCompactSupport k) (hm : (∫ x, k x) = 1)
    (hz : IsPair P Z ρ (fun x => 1+α*targetKernel k x))
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] (Q : ∀ n, Measure (Ξ n))
    (Y : ∀ n, Ξ n → Measure (Space d)) {δ : ℕ → ℝ} (v : ℕ → Space d → ℝ)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 ≤ δ n)
    (hw : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ F : ℝ → ℝ, Continuous F → (∃ B, ∀ x, 0 ≤ x → |F x| ≤ B) →
      Tendsto (fun n => ∫ z, F (shot (Y n) f z) ∂Q n) atTop (𝓝 (∫ z, F (shot Z f z) ∂P)))
    (he : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ t : ℝ, 0 < t → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      |(∫ z, shot (Y n) f z * exp (-(t*shot (Y n) f z)) ∂Q n) -
       ρ * (∫ x, f x * exp (-(t*f x))) * (∫ z, exp (-(t*shot (Y n) f z)) ∂Q n)| ≤
       A * √((∫ x, |v n x|)*δ n)) :
    Tendsto (fun n => ∫ x, |v n x|) atTop atTop := by
  obtain ⟨f,hf,hf',hn,hi,hgap⟩ := excess_variance hr ha hs hc hm hz
  have hj : Integrable f volume := hf.integrable_of_hasCompactSupport hf'
  have hk : Integrable (fun x => f x * f x) volume := (hf.mul hf).integrable_of_hasCompactSupport (hf'.mul_right (f':=f))
  obtain ⟨hi',hm'⟩ := shot_general hz hf.measurable hj hn
  have hx : Measurable (shot Z f) :=
    ((Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp hz.measurable).ennreal_toReal
  let U := fun (t : ℝ) (n : ℕ) => ∫ z, shot (Y n) f z * exp (-(t*shot (Y n) f z)) ∂Q n
  let V := fun (t : ℝ) (n : ℕ) => ρ * (∫ x, f x * exp (-(t*f x))) *
    (∫ z, exp (-(t*shot (Y n) f z)) ∂Q n)
  refine variance_forces_divergence (U:=U) (V:=V) hx (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hi' hi hf.measurable (ae_of_all _ hn) hj hk hm' hgap.ne' hd hp ?_ ?_ (he f hf hf' hn)
  · intro t ht
    exact hw f hf hf' hn (fun x => x * exp (-(t*x)))
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)) ⟨1/t,fun _ h => damped_bounded ht h⟩
  · intro t ht
    have h : ∀ x : ℝ, 0 ≤ x → |exp (-(t*x))| ≤ 1 := by
      intro x hx'
      rw [abs_of_pos (exp_pos _),exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg ht.le hx')
    exact (hw f hf hf' hn (fun x => exp (-(t*x))) (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
      ⟨1,h⟩).const_mul _

#print axioms damped_bounded
#print axioms target_divergence
end Paper2.Insertion
end
