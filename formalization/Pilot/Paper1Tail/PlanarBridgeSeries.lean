import Pilot.Paper1Tail.PlanarAnnuli
import Pilot.Paper1Full.RiskSummability

/-! Absolute integration over all levels, colors and table entries.
This step uses only the annular envelope and the known geometric series. -/
open MeasureTheory Metric Set Paper1Tail.Kernel Paper1Full.RiskSummability
noncomputable section
namespace Paper1Tail.Planar.Bridge
variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω} {M S : ℝ}
set_option maxHeartbeats 1900000

def total (g : ℕ → Fin 4 → J → Ω → ℝ) (Λ : ℝ) (j : ℕ) (z : Ω) :=
  ∑ c, Λ * ∑' q, g j c q z

def variation (g : ℕ → Fin 4 → J → Ω → ℝ) (Λ : ℝ) (j : ℕ) (z : Ω) :=
  ∑ c, |Λ| * ∑' q, ‖g j c q z‖

theorem geometric_sum {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j)
    (h : ∀ j, u j ≤ M/(S*100^j)^2) : Summable u := by
  refine Summable.of_nonneg_of_le hu ?_ (penalty_sum.summable.mul_left (M/S^2))
  intro j
  refine (h j).trans_eq ?_
  rw [mul_pow,div_mul_eq_div_div,div_eq_mul_inv (M/S^2)]
  have he : (((100:ℝ)^j)^2)⁻¹ = penalty j := by
    apply mul_right_cancel₀ (show ((100:ℝ)^j)^2 ≠ 0 by positivity)
    rw [inv_mul_cancel₀ (by positivity),penalty_cancel]
  rw [he]

theorem variation_int (g : ℕ → Fin 4 → J → Ω → ℝ) (Λ : ℝ)
    (hi : ∀ j c, Integrable (fun z => ∑' q, ‖g j c q z‖) μ)
    (hb : ∀ j c, (∫ z, ∑' q, ‖g j c q z‖ ∂μ) ≤ M/(S*100^j)^2) :
    (∀ j, Integrable (variation g Λ j) μ) ∧
    Summable (fun j => ∫ z, ‖variation g Λ j z‖ ∂μ) := by
  have hh (j c) := (hi j c).const_mul |Λ|
  refine ⟨fun j => integrable_finset_sum _ fun c _ => hh j c,?_⟩
  refine geometric_sum (M:=4 * |Λ| * M) (S:=S) (fun j => integral_nonneg fun _ => norm_nonneg _) ?_
  intro j
  have hn (z) : 0 ≤ variation g Λ j z := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  simp only [fun z => Real.norm_of_nonneg (hn z)]
  unfold variation
  rw [integral_finset_sum _ fun c _ => hh j c]
  refine (Finset.sum_le_sum (g:=fun _ => |Λ| * (M/(S*100^j)^2)) fun c _ => ?_).trans_eq ?_
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb j c) (abs_nonneg _)
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

theorem total_bound (g : ℕ → Fin 4 → J → Ω → ℝ) (Λ : ℝ)
    (hs : ∀ j c, ∀ᵐ z ∂μ, Summable (fun q => ‖g j c q z‖)) (j : ℕ) :
    ∀ᵐ z ∂μ, ‖total g Λ j z‖ ≤ ‖variation g Λ j z‖ := by
  filter_upwards [ae_all_iff.mpr (hs j)] with z hz
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun c _ => ?_) (le_abs_self _))
  rw [norm_mul,Real.norm_eq_abs Λ]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hz c)) (abs_nonneg _)

theorem series_int (g : ℕ → Fin 4 → J → Ω → ℝ) (Λ : ℝ)
    (hs : ∀ j c, ∀ᵐ z ∂μ, Summable (fun q => ‖g j c q z‖))
    (hi : ∀ j c, Integrable (fun z => ∑' q, ‖g j c q z‖) μ)
    (hb : ∀ j c, (∫ z, ∑' q, ‖g j c q z‖ ∂μ) ≤ M/(S*100^j)^2)
    (hv : ∀ j c, Integrable (fun z => ∑' q, g j c q z) μ) :
    (∀ᵐ z ∂μ, Summable (fun j => ‖variation g Λ j z‖)) ∧
    Integrable (fun z => ∑' j, variation g Λ j z) μ ∧
    (∀ᵐ z ∂μ, Summable (fun j => ‖total g Λ j z‖)) ∧
    Integrable (fun z => ∑' j, total g Λ j z) μ ∧
    (∫ z, ∑' j, total g Λ j z ∂μ) = ∑' j, ∫ z, total g Λ j z ∂μ := by
  obtain ⟨ha,ha'⟩ := variation_int g Λ hi hb
  have ht (j) : Integrable (total g Λ j) μ :=
    integrable_finset_sum _ fun c _ => (hv j c).const_mul Λ
  have ht' : Summable (fun j => ∫ z, ‖total g Λ j z‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => integral_mono_ae (ht j).norm (ha j).norm (total_bound g Λ hs j)) ha'
  obtain ⟨ha₁,ha₂⟩ := tsum_integrable _ ha ha'
  obtain ⟨ht₁,ht₂⟩ := tsum_integrable _ ht ht'
  exact ⟨ha₁,ha₂,ht₁,ht₂,(integral_tsum_of_summable_integral_norm ht ht').symm⟩

#print axioms total
#print axioms variation
#print axioms geometric_sum
#print axioms variation_int
#print axioms total_bound
#print axioms series_int
end Paper1Tail.Planar.Bridge
end
