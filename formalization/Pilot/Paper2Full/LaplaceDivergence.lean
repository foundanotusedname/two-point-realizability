import Pilot.Paper2Full.LaplaceVariance
import Mathlib.Data.Real.Sqrt

/-! Incompatibility of a non-Poisson variance with an asymptotically
small insertion error on a subsequence of bounded potential norms. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Paper2.Insertion
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {m : Measure E} {X : Ω → ℝ} {f : E → ℝ} {ρ : ℝ}

theorem error_diverges {v δ u : ℕ → ℝ} {c A : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A)
    (hd : Tendsto δ atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 ≤ δ n)
    (hu : Tendsto u atTop (𝓝 0)) (he : ∀ᶠ n in atTop, c ≤ u n + A * √(v n * δ n))
    (hn : c ≠ 0) : Tendsto v atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have ht : Tendsto (fun n => u n + A * √(b * δ n)) atTop (𝓝 0) := by
    simpa using hu.add ((hd.const_mul b).sqrt.const_mul A)
  filter_upwards [he,hp,ht.eventually (gt_mem_nhds (lt_of_le_of_ne hc hn.symm))] with n h hδ hlt
  by_contra! hv
  exact (not_lt_of_ge (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv.le hδ)) ha)))) hlt

theorem variance_forces_divergence (hx : Measurable X) (hn : ∀ᵐ z ∂P, 0 ≤ X z)
    (hi : Integrable X P) (hs : Integrable (fun z => X z * X z) P)
    (hf : Measurable f) (hp : ∀ᵐ x ∂m, 0 ≤ f x) (hj : Integrable f m)
    (hk : Integrable (fun x => f x * f x) m) (hm : (∫ z, X z ∂P) = ρ * ∫ x, f x ∂m)
    (hex : (∫ z, X z * X z ∂P) - (∫ z, X z ∂P)^2 ≠ ρ * ∫ x, f x * f x ∂m)
    {v δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (hdp : ∀ᶠ n in atTop, 0 ≤ δ n)
    {U V : ℝ → ℕ → ℝ} (hu : ∀ t, 0 < t → Tendsto (U t) atTop
      (𝓝 (∫ z, X z * exp (-(t*X z)) ∂P)))
    (hv : ∀ t, 0 < t → Tendsto (V t) atTop
      (𝓝 (ρ * (∫ x, f x * exp (-(t*f x)) ∂m) * ∫ z, exp (-(t*X z)) ∂P)))
    (he : ∀ t, 0 < t → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, |U t n - V t n| ≤ A * √(v n * δ n)) :
    Tendsto v atTop atTop := by
  by_contra hbad
  apply hex
  apply poisson_variance hx hn hi hs hf hp hj hk hm
  intro t ht
  obtain ⟨A,hA,ha⟩ := he t ht
  let a := (∫ z, X z * exp (-(t*X z)) ∂P) -
    ρ * (∫ x, f x * exp (-(t*f x)) ∂m) * ∫ z, exp (-(t*X z)) ∂P
  have hlim : Tendsto (fun n => |a - (U t n - V t n)|) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => U t n - V t n) atTop (𝓝 a) := (hu t ht).sub (hv t ht)
    simpa only [sub_self,abs_zero] using (hh.const_sub a).abs
  by_contra hne
  refine hbad (error_diverges (abs_nonneg a) hA hd hdp hlim ?_ (abs_ne_zero.mpr (sub_ne_zero.mpr hne)))
  filter_upwards [ha] with n h
  linarith only [abs_sub_abs_le_abs_sub a (U t n - V t n),h]

#print axioms error_diverges
#print axioms variance_forces_divergence
end Paper2.Insertion
end
