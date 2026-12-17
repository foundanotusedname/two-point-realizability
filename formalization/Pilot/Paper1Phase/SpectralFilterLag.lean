import Pilot.Paper1Phase.SpectralFilterAngle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! A single sequence of covariance lags suffices for the real spectral
isometry. Only the measure preserving forward shift is used. -/
open MeasureTheory Real Set Function
open scoped InnerProductSpace
noncomputable section
namespace Paper1Phase.Spectral

theorem lag_inner (z : ℂ) (hz : ‖z‖ = 1) (i k : ℕ) :
    ⟪z ^ i,z ^ (k+i)⟫_ℝ = ⟪(1:ℂ),z ^ k⟫_ℝ := by
  have h := norm_sub_sq_real (z^i) (z^(k+i))
  have h' := norm_sub_sq_real (1 : ℂ) (z^k)
  have hd : ‖z^i - z^(k+i)‖ = ‖(1:ℂ) - z^k‖ := by
    rw [pow_add, show z^i - z^k * z^i = (1-z^k) * z^i by ring,
      norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [hd, norm_pow, norm_pow, hz] at h
  rw [norm_one, norm_pow, hz] at h'
  simp only [one_pow] at h h'
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

theorem stationary_lag (ht : MeasurePreserving T μ μ) {Y : Ω → ℝ} (hY : Measurable Y)
    (i k : ℕ) : (∫ ω, Y (T^[i] ω) * Y (T^[k+i] ω) ∂μ) = ∫ ω, Y ω * Y (T^[k] ω) ∂μ := by
  let f : Ω → ℝ := fun ω => Y ω * Y (T^[k] ω)
  have hf : Measurable f := hY.mul (hY.comp (ht.iterate k).measurable)
  have h := integral_map (μ := μ) (ht.iterate i).measurable.aemeasurable hf.aestronglyMeasurable
  rw [(ht.iterate i).map_eq] at h
  simpa only [f, iterate_add_apply] using h.symm

theorem lag_gram (ht : MeasurePreserving T μ μ) {Y : Ω → ℝ} (hY : Measurable Y)
    {s : ℝ → ℝ} (hc : ∀ k : ℕ, (∫ ω, Y ω * Y (T^[k] ω) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪(1:ℂ), frequency t ^ k⟫_ℝ) :
    ∀ i j : ℕ, (∫ ω, Y (T^[i] ω) * Y (T^[j] ω) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪frequency t ^ i, frequency t ^ j⟫_ℝ := by
  have ordered (i j : ℕ) (hij : i ≤ j) : (∫ ω, Y (T^[i] ω) * Y (T^[j] ω) ∂μ) =
      ∫ t in Ioc (-π) π, s t / (2 * π) * ⟪frequency t ^ i, frequency t ^ j⟫_ℝ := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_comm i k,stationary_lag ht hY,hc k]
    apply integral_congr_ae
    exact ae_of_all _ fun t => congrArg (fun v : ℝ => s t / (2 * π) * v)
      (lag_inner (frequency t) (by simp [frequency]) i k).symm
  intro i j
  rcases le_total i j with h | h
  · exact ordered i j h
  · trans ∫ ω, Y (T^[j] ω) * Y (T^[i] ω) ∂μ
    · exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
    rw [ordered j i h]
    apply integral_congr_ae
    exact ae_of_all _ fun t => congrArg (fun v : ℝ => s t / (2 * π) * v)
      (real_inner_comm (frequency t ^ i) (frequency t ^ j))

theorem binary_memLp [IsProbabilityMeasure μ] {X : Ω → ℤ} (hX : Measurable X)
    (hb : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) {φ : ℝ} (hp : 0 < φ) (hq : φ < 1) :
    MemLp (fun ω => (X ω : ℝ) - φ) 2 μ := by
  have hcast : Measurable (fun ω => (X ω : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hX
  refine MemLp.of_bound ((hcast.sub measurable_const).aestronglyMeasurable) 1 ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> rcases hω with h | h <;> rw [h] <;> simp only [Int.cast_zero,Int.cast_one] <;> linarith

#print axioms lag_inner
#print axioms stationary_lag
#print axioms lag_gram
#print axioms binary_memLp
end Paper1Phase.Spectral
end
