import Pilot.Paper1Closure.CountMoments

/-! Integrating a finite list of displacements in a common window. Bounds
on absolute sums are retained even when the events of interest have zero
probability. No exchange of an uncontrolled infinite sum is needed. -/
open MeasureTheory Finset Paper1Full.Resampling
noncomputable section
namespace Paper1.Closure
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {f : Ω → Grid d → ℝ} {D : Finset (Grid d)} {B : ℝ}

omit [IsProbabilityMeasure μ] in
theorem finite_row_zero (hm : ∀ h, Integrable (fun w => f w h) μ)
    (hs : ∀ᵐ w ∂μ, ∀ h, h ∉ D → f w h = 0) (hz : ∀ᵐ w ∂μ, (∑' h, f w h) = 0) :
    (Function.support (fun h => ∫ w, f w h ∂μ)).Finite ∧
      HasSum (fun h => ∫ w, f w h ∂μ) 0 := by
  have ho (h : Grid d) (hh : h ∉ D) : (∫ w, f w h ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with w hw
    exact hw h hh
  have he : (∑ h ∈ D, ∫ w, f w h ∂μ) = 0 := by
    rw [← integral_finset_sum _ (fun h _ => hm h)]
    apply integral_eq_zero_of_ae
    filter_upwards [hs,hz] with w hw he
    exact (tsum_eq_sum hw).symm.trans he
  constructor
  · refine (finite_toSet D).subset ?_
    intro h hh
    by_contra hn
    exact hh (ho h hn)
  · have h := hasSum_sum_of_ne_finset_zero ho
    rw [he] at h
    exact h

theorem finite_row_norm (hm : ∀ h, Integrable (fun w => f w h) μ)
    (hs : ∀ᵐ w ∂μ, ∀ h, h ∉ D → f w h = 0) {E : Set Ω} (hE : MeasurableSet E)
    (hb : ∀ᵐ w ∂μ, (∑' h, |f w h|) ≤ E.indicator (fun _ => B) w) :
    Summable (fun h => ∫ w, f w h ∂μ) ∧ (∑' h, |∫ w, f w h ∂μ|) ≤ μ.real E * B := by
  have ho (h : Grid d) (hh : h ∉ D) : (∫ w, f w h ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with w hw
    exact hw h hh
  refine ⟨summable_of_ne_finset_zero (s:=D) ho,?_⟩
  rw [tsum_eq_sum (s:=D) (fun h hh => by rw [ho h hh,abs_zero])]
  calc
    _ ≤ ∑ h ∈ D, ∫ w, |f w h| ∂μ := by
      refine sum_le_sum fun h _ => ?_
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (fun w => f w h)
    _ = ∫ w, ∑ h ∈ D, |f w h| ∂μ := (integral_finset_sum _ (fun h _ => (hm h).abs)).symm
    _ ≤ ∫ w, E.indicator (fun _ => B) w ∂μ := by
      apply integral_mono_ae (integrable_finset_sum _ (fun h _ => (hm h).abs))
        ((integrable_const _).indicator hE)
      filter_upwards [hs,hb] with w hw hb'
      rw [tsum_eq_sum (s:=D) (fun h hh => by rw [hw h hh,abs_zero])] at hb'
      exact hb'
    _ = μ.real E * B := by rw [integral_indicator hE,setIntegral_const,smul_eq_mul]

#print axioms finite_row_zero
#print axioms finite_row_norm
end Paper1.Closure
end
