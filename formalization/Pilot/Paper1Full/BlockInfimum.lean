import Pilot.Paper1Full.BlockUpper

/-! The infimum ranges over all measurable iid label spaces and all radii at most r. -/
open MeasureTheory ProbabilityTheory Filter
open Paper1Full.Resampling Paper1Full.Prediction Paper1Full.BlockUpper
noncomputable section
namespace Paper1Full.BlockInfimum

def achieved (d r : ℕ) (φ : ℝ) : Set ℝ := {χ | ∃ (A : Type) (_m : MeasurableSpace A)
    (μ : Measure A) (_hp : IsProbabilityMeasure μ) (k : ℕ) (F : (box d k → A) → Bool),
    k ≤ r ∧ Measurable F ∧ density μ F = φ ∧
    Tendsto (fun n : ℕ => variance (count F (cube d n)) (iid μ (Grid d)) / (n:ℝ)^d)
      atTop (nhds χ)}

theorem fixed_density (d r : ℕ) (hr : 2 ≤ r) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) :
    let δ := alpha φ / 2^d
    (achieved d r φ).Nonempty ∧
    δ*(1-δ) / (4:ℝ)^d / ((r:ℝ)+1)^d ≤ sInf (achieved d r φ) ∧
    sInf (achieved d r φ) ≤ (16:ℝ)^d / ((r:ℝ)+1)^d := by
  intro δ
  obtain ⟨k,F,χ,hk,hF,hφ,hlim,hup⟩ := matching_upper d h0.le h1.le r hr
  letI : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob
  have hex : χ ∈ achieved d r φ := ⟨ℝ × ℝ,inferInstance,labels,inferInstance,k,F,hk,hF,hφ,hlim⟩
  have hd0 : 0 < δ := div_pos (lt_min h0 (sub_pos.mpr h1)) (by positivity)
  have hd1 : δ ≤ 1 := by
    rw [show δ = alpha φ / 2^d by rfl,div_le_iff₀ (by positivity),one_mul]
    exact (min_le_left _ _).trans (h1.le.trans (one_le_pow₀ (by norm_num)))
  have hlow : ∀ y ∈ achieved d r φ, δ*(1-δ) / (4:ℝ)^d / ((r:ℝ)+1)^d ≤ y := by
    rintro y ⟨A,m,μ,hm,j,G,hj,hG,hφ',ht⟩
    have hm0 : 0 < density μ G := hφ'.symm ▸ h0
    have hm1 : density μ G < 1 := hφ'.symm ▸ h1
    obtain ⟨z,hz,hb⟩ := block_factor_variance_limit μ G hG hm0 hm1
    have he := tendsto_nhds_unique hz ht
    rw [hφ',he] at hb
    refine le_trans ?_ hb
    rw [show δ*(1-δ)/(4:ℝ)^d/((r:ℝ)+1)^d = δ*(1-δ)/(4*((r:ℝ)+1))^d by
      rw [mul_pow]; ring]
    have hle : 4*(j:ℝ)+2 ≤ 4*((r:ℝ)+1) := by
      have : (j:ℝ) ≤ r := by exact_mod_cast hj
      linarith
    exact div_le_div_of_nonneg_left (mul_nonneg hd0.le (sub_nonneg.mpr hd1))
      (by positivity) (pow_le_pow_left₀ (by positivity) hle d)
  exact ⟨⟨χ,hex⟩,le_csInf ⟨χ,hex⟩ hlow,(csInf_le ⟨_,hlow⟩ hex).trans hup⟩

#print axioms fixed_density
end Paper1Full.BlockInfimum
end
