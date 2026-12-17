import Pilot.Paper1Tail.PivotalFreeze
import Pilot.Paper1Tail.PivotalExpect

/-! Passing to the infinite output using eventual constancy. -/
open MeasureTheory Finset Filter Paper1Full.Resampling
open scoped Topology
noncomputable section
namespace Paper1Tail.Pivotal
variable {d : ℕ} {φ : ℝ}

def value (φ : ℝ) (x : Grid d) (ω : Field d) : ℝ := bit (output φ x ω)

theorem value_measurable (φ : ℝ) (x : Grid d) : Measurable (value φ x) :=
  (measurable_of_finite (fun b : Bool => (bit b : ℝ))).comp (output_measurable φ x)

theorem value_binary (φ : ℝ) (x : Grid d) (ω : Field d) : binary (value φ x ω) := by
  cases he : output φ x ω <;> simp [binary,value,bit,he]

theorem value_limit (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (x : Grid d) :
    ∀ᵐ ω ∂source d, Tendsto (fun n => loads φ ω n x) atTop (𝓝 (value φ x ω)) := by
  filter_upwards [terminates hd hφ x] with ω hω
  obtain ⟨k,hk⟩ := hω
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with j hj
  exact (output_frozen hφ ω x hk).trans (loads_frozen hφ ω hj x hk).symm

theorem output_mean (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (x : Grid d) :
    (∫ ω, value φ x ω ∂source d) = φ := by
  have h := tendsto_integral_of_dominated_convergence
    (F:=fun n (ω : Field d) => loads φ ω n x) (f:=value φ x) (fun _ => (1:ℝ))
    (fun n => ((measurable_pi_apply x).comp (loads_measurable φ n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (loads_range hφ ω n x).1] using (loads_range hφ ω n x).2)
    (value_limit hd hφ x)
  simp_rw [fun n => loads_mean hφ n x] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem product_limit (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) (x y : Grid d) :
    Tendsto (fun n => ∫ ω, loads φ ω n x * loads φ ω n y ∂source d) atTop
      (𝓝 (∫ ω, value φ x ω * value φ y ω ∂source d)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (loads_product_integrable hφ n x y).aestronglyMeasurable) (integrable_const _)
  · intro n
    refine ae_of_all _ fun ω => ?_
    have hh := pair_range _ (loads_range hφ ω n) x y
    simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2
  · filter_upwards [value_limit hd hφ x,value_limit hd hφ y] with ω hx hy
    exact hx.mul hy

def cov (φ : ℝ) (x : Grid d) := (∫ ω, value φ 0 ω * value φ x ω ∂source d) - φ^2

theorem cov_zero (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) :
    cov φ (0 : Grid d) = φ*(1-φ) := by
  have he (ω : Field d) : value φ 0 ω * value φ 0 ω = value φ 0 ω := by
    rcases value_binary φ 0 ω with h|h <;> simp [h]
  simp_rw [cov,he,output_mean hd hφ]
  ring

theorem cov_nonpos (hd : 0 < d) (hφ : 0 ≤ φ ∧ φ ≤ 1) {x : Grid d} (hx : x ≠ 0) :
    cov φ x ≤ 0 := by
  have ha : Antitone (fun n => ∫ ω, loads φ ω n 0 * loads φ ω n x ∂source d) :=
    antitone_nat_of_succ_le (fun n => loads_product hφ n hx.symm)
  apply sub_nonpos.mpr
  apply le_of_tendsto (product_limit hd hφ 0 x)
  exact Eventually.of_forall fun n => (ha (Nat.zero_le n)).trans (by simp [loads,pow_two])

#print axioms value_measurable
#print axioms value_binary
#print axioms value_limit
#print axioms output_mean
#print axioms product_limit
#print axioms cov_zero
#print axioms cov_nonpos
end Paper1Tail.Pivotal
end
