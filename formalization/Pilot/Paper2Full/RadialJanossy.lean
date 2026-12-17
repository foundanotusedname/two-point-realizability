import Pilot.Paper2Full.WindowCampbell

/-! Resolving an insertion identity by the number of particles in a
measurable window. The test may depend on the entire configuration. -/
open Set MeasureTheory Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2000000
variable {E : Type} [MeasurableSpace E]

def sector (s : Set E) (n : ℕ) (H : Measure E → ℝ≥0∞) (ξ : Measure E) : ℝ≥0∞ :=
  if ξ s = (n:ℝ≥0∞) then H ξ else 0

theorem sector_measurable {s : Set E} (hs : MeasurableSet s) (n : ℕ)
    {H : Measure E → ℝ≥0∞} (hh : Measurable H) : Measurable (sector s n H) := by
  have he : MeasurableSet {ξ : Measure E | ξ s = (n:ℝ≥0∞)} :=
    (Measure.measurable_coe hs) (measurableSet_singleton _)
  unfold sector
  exact Measurable.ite he hh measurable_const

theorem sector_succ {s : Set E} (hs : MeasurableSet s) (n : ℕ)
    (H : Measure E → ℝ≥0∞) (ξ : Measure E) {a : E} (ha : a ∈ s) :
    sector s (n+1) H (ξ + Measure.dirac a) = sector s n (fun η => H (η + Measure.dirac a)) ξ := by
  have he : (ξ + Measure.dirac a) s = ((n+1:ℕ):ℝ≥0∞) ↔ ξ s = (n:ℝ≥0∞) := by
    rw [Measure.add_apply,Measure.dirac_apply' _ hs,indicator_of_mem ha,Pi.one_apply,Nat.cast_succ]
    constructor
    · intro h
      exact le_antisymm (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top h.le)
        (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top h.ge)
    · intro h
      rw [h]
  simp only [sector,he]

theorem sector_origin {s : Set E} (hs : MeasurableSet s) (H : Measure E → ℝ≥0∞)
    (ξ : Measure E) : sector s 0 H ξ = if ξ s = 0 then H (ξ.restrict sᶜ) else 0 := by
  by_cases hx : ξ s = 0
  · have he : ξ.restrict sᶜ = ξ := by
      have h := Measure.restrict_add_restrict_compl (μ:=ξ) hs
      rwa [Measure.restrict_eq_zero.mpr hx,zero_add] at h
    simp [sector,hx,he]
  · simp [sector,hx]

theorem janossy_step (P : Measure (Measure E)) {s : Set E} (hs : MeasurableSet s)
    (μ : Measure E) (z : ℝ≥0∞) (U : Measure E → E → ℝ≥0∞)
    (h : ∀ G : Measure E → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, z * U ξ a * G (ξ + Measure.dirac a) ∂P ∂μ)
    (n : ℕ) {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    ((n:ℝ≥0∞)+1) * (∫⁻ ξ, sector s (n+1) H ξ ∂P) =
      ∫⁻ a in s, ∫⁻ ξ, sector s n (fun η => z * U η a * H (η + Measure.dirac a)) ξ ∂P ∂μ := by
  rw [← lintegral_const_mul _ (sector_measurable hs (n+1) hh)]
  refine Eq.trans ?_ ((h _ (sector_measurable hs (n+1) hh)).trans ?_)
  · apply lintegral_congr
    intro ξ
    unfold sector
    split_ifs with hx
    · rw [hx,Nat.cast_succ]
    · rw [mul_zero,mul_zero]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs] with a ha
    apply lintegral_congr
    intro ξ
    rw [sector_succ hs n H ξ ha]
    unfold sector
    split_ifs <;> simp

#print axioms sector_measurable
#print axioms sector_succ
#print axioms sector_origin
#print axioms janossy_step
end Paper2.Selection
end
