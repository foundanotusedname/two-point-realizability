import Pilot.Paper2Full.CanSpatialWindow
import Pilot.Paper2Full.CanSpatialLimit

/-! The same subsequence works for almost every configuration. Neither a
geometric assumption on the windows nor an ergodicity assumption is used. -/
open MeasureTheory Set Filter Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal Topology
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 2200000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k f : Space d → ℝ} {s : Set (Space d)}

def spatialAverage (s : Set (Space d)) (f : Space d → ℝ) (ξ : Measure (Space d)) :=
  (∫ x in s, ∫ y, f (x-y) ∂ξ) / (volume s).toReal

theorem spatial_mse (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hf : Measurable f)
    (hi : Integrable f) (h0 : ∀ x, 0 ≤ f x) (hv : 0 < (volume s).toReal) :
    let J := ∫ u, f u
    Integrable (fun ω => (spatialAverage s f (Z ω) - ρ*J)^2) P ∧
      (∫ ω, (spatialAverage s f (Z ω) - ρ*J)^2 ∂P) ≤ J^2 * (ρ+ρ^2*α)/(volume s).toReal := by
  intro J
  have ht : volume s ≠ ∞ := (ENNReal.toReal_pos_iff.mp hv).2.ne
  obtain ⟨hm,hw,he⟩ := spatial_weight_data hf hi ht
  have hp (y : Space d) : 0 ≤ spatialWeight s f y := integral_nonneg (fun x => h0 (x-y))
  have hfu := spatial_fubini h hf hi h0 ht
  have hJ : 0 ≤ J := integral_nonneg h0
  rcases hJ.eq_or_lt with hj|hj
  · have hz : spatialWeight s f = fun _ => 0 := by
      funext y
      exact le_antisymm ((spatial_le hi h0 s y).trans_eq hj.symm) (hp y)
    have heq : (fun ω => (spatialAverage s f (Z ω) - ρ*J)^2) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hfu] with ω hω
      simp [spatialAverage,hω.2,hz,← hj]
    refine ⟨(integrable_const (0 : ℝ)).congr heq.symm,?_⟩
    rw [integral_congr_ae heq]
    simp [← hj]
  let W := fun y => spatialWeight s f y / J
  have hW : Measurable W := hm.div_const _
  have hW0 (y) : 0 ≤ W y := div_nonneg (hp y) hj.le
  have hW1 (y) : W y ≤ 1 := (div_le_one hj).mpr (spatial_le hi h0 s y)
  have hmass : (∫ y, W y) = (volume s).toReal := by
    unfold W
    rw [integral_div,he]
    exact mul_div_cancel_right₀ _ hj.ne'
  have hnorm := normalized_test ha hs hc hn hk h hW (hw.div_const J) hW0 hW1 (hmass.symm ▸ hv)
  dsimp only at hnorm
  rw [hmass] at hnorm
  let B := fun ω => (shot Z W ω / (volume s).toReal - ρ)^2
  have heq : (fun ω => (spatialAverage s f (Z ω) - ρ*J)^2) =ᵐ[P] fun ω => J^2 * B ω := by
    filter_upwards [hfu] with ω hω
    have hshot : (∫ y, W y ∂Z ω) = shot Z W ω :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW0) hW.aestronglyMeasurable
    have hs' : (∫ y, spatialWeight s f y ∂Z ω) = J * shot Z W ω := by
      rw [← hshot,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => (mul_div_cancel₀ _ hj.ne').symm)
    unfold spatialAverage B
    rw [hω.2,hs']
    ring
  refine ⟨(hnorm.1.const_mul (J^2)).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hnorm.2 (sq_nonneg _)

theorem spatial_subsequence (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u)) (hf : Measurable f)
    (hi : Integrable f) (h0 : ∀ x, 0 ≤ f x) {D : ℕ → Set (Space d)}
    (hD : Tendsto (fun n => (volume (D n)).toReal) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun i => (∫ x in D (φ i), ∫ y, f (x-y) ∂Z ω) / (volume (D (φ i))).toReal)
        atTop (𝓝 (ρ * ∫ u, f u)) := by
  have hcvg : TendstoInMeasure P (fun n ω => spatialAverage (D n) f (Z ω)) atTop
      (fun _ => ρ * ∫ u, f u) := by
    apply spatial_in_measure (C:=(∫ u, f u)^2 * (ρ+ρ^2*α)) hD
    filter_upwards [hD.eventually (eventually_gt_atTop 0)] with n hvol
    exact spatial_mse ha hs hc hn hk h hf hi h0 hvol
  exact hcvg.exists_seq_tendsto_ae

#print axioms spatial_mse
#print axioms spatial_subsequence
end Paper2.Canonical
end
