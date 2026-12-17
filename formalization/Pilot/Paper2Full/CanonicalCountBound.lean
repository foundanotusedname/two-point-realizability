import Pilot.Paper2Full.CanonicalConcentration

/-! Arbitrary windows of finite positive volume. The position of the
window and the regularity of its boundary are irrelevant for the bound. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Measure (Space d)} {ρ α : ℝ} {k f : Space d → ℝ}


theorem normalized_count (ha : 0 ≤ α) (hs : Continuous k) (hc : HasCompactSupport k)
    (hn : ∀ u, 0 ≤ k u) (hk : (∫ u, k u) = 1)
    (h : IsPair P Z ρ (fun u => 1+α*targetKernel k u))
    {s : Set (Space d)} (hm : MeasurableSet s) (hv : 0 < volume s) (ht : volume s ≠ ∞) :
    Integrable (fun ω => ((Z ω s).toReal / (volume s).toReal - ρ)^2) P ∧
      (∫ ω, ((Z ω s).toReal / (volume s).toReal - ρ)^2 ∂P) ≤ (ρ+ρ^2*α)/(volume s).toReal := by
  let F : Space d → ℝ := s.indicator (fun _ => 1)
  have hf : Measurable F := measurable_const.indicator hm
  have hi : Integrable F volume := by
    apply (integrable_indicator_iff hm).mpr
    exact integrableOn_const.mpr (Or.inr ht.lt_top)
  have h0 (x : Space d) : 0 ≤ F x := by by_cases hx : x ∈ s <;> simp [F,hx]
  have h1 (x : Space d) : F x ≤ 1 := by by_cases hx : x ∈ s <;> simp [F,hx]
  have he : (∫ x, F x) = (volume s).toReal := by
    unfold F
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hp : 0 < ∫ x, F x := he.symm ▸ ENNReal.toReal_pos hv.ne' ht
  have eF : (fun x => ENNReal.ofReal (F x)) = s.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [F,hx]
  have eX (ω : Ω) : shot Z F ω = (Z ω s).toReal := by
    unfold shot
    rw [eF,lintegral_indicator hm,setLIntegral_one]
  have hb := normalized_test ha hs hc hn hk h hf hi h0 h1 hp
  simpa only [he,eX] using hb

#print axioms normalized_count
end Paper2.Canonical
end
