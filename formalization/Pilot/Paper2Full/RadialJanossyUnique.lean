import Pilot.Paper2Full.RadialJanossy

/-! Equality of empty-window distributions and a common insertion rate
determine the law on the whole space, provided the count in the window
is finite and integer valued almost surely. -/
open Set MeasureTheory Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {E : Type} [MeasurableSpace E]

theorem sector_sum (P : Measure (Measure E)) {s : Set E} (hs : MeasurableSet s)
    (hp : ∀ᵐ ξ ∂P, ∃ n : ℕ, ξ s = (n:ℝ≥0∞)) {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ ξ, H ξ ∂P) = ∑' n, ∫⁻ ξ, sector s n H ξ ∂P := by
  rw [← lintegral_tsum (fun n => (sector_measurable hs n hh).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [hp] with ξ hξ
  obtain ⟨k,hk⟩ := hξ
  rw [tsum_eq_single k]
  · simp only [sector,if_pos hk]
  intro n hne
  exact if_neg (fun h => hne (Nat.cast_injective (h.symm.trans hk)))

theorem janossy_unique (P Q : Measure (Measure E)) {s : Set E} (hs : MeasurableSet s)
    (μ : Measure E) (z : ℝ≥0∞) {U : Measure E → E → ℝ≥0∞}
    (hu : ∀ a, Measurable (fun ξ => U ξ a))
    (hp : ∀ᵐ ξ ∂P, ∃ n : ℕ, ξ s = (n:ℝ≥0∞)) (hq : ∀ᵐ ξ ∂Q, ∃ n : ℕ, ξ s = (n:ℝ≥0∞))
    (hP : ∀ G : Measure E → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, z * U ξ a * G (ξ + Measure.dirac a) ∂P ∂μ)
    (hQ : ∀ G : Measure E → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂Q) = ∫⁻ a in s, ∫⁻ ξ, z * U ξ a * G (ξ + Measure.dirac a) ∂Q ∂μ)
    (h0 : ∀ H : Measure E → ℝ≥0∞, Measurable H →
      (∫⁻ ξ, sector s 0 H ξ ∂P) = ∫⁻ ξ, sector s 0 H ξ ∂Q) : P = Q := by
  have h (n : ℕ) (H : Measure E → ℝ≥0∞) (hh : Measurable H) :
      (∫⁻ ξ, sector s n H ξ ∂P) = ∫⁻ ξ, sector s n H ξ ∂Q := by
    induction n generalizing H with
    | zero => exact h0 H hh
    | succ n ih =>
      have hne : (n:ℝ≥0∞)+1 ≠ 0 := (zero_lt_one.trans_le (le_add_left le_rfl)).ne'
      have hfin : (n:ℝ≥0∞)+1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
      have he := (janossy_step P hs μ z U hP n hh).trans (Eq.trans
        (lintegral_congr (μ:=μ.restrict s) fun a => ih (fun η => z * U η a * H (η + Measure.dirac a))
          ((measurable_const.mul (hu a)).mul (hh.comp (measurable_id.add measurable_const))))
        (janossy_step Q hs μ z U hQ n hh).symm)
      have h' := congrArg (fun a : ℝ≥0∞ => ((n:ℝ≥0∞)+1)⁻¹ * a) he
      simpa only [← mul_assoc,ENNReal.inv_mul_cancel hne hfin,one_mul] using h'
  ext B hB
  have hmeas : Measurable (B.indicator (1 : Measure E → ℝ≥0∞)) := measurable_one.indicator hB
  rw [← lintegral_indicator_one (μ:=P) hB,← lintegral_indicator_one (μ:=Q) hB,
    sector_sum P hs hp hmeas,sector_sum Q hs hq hmeas]
  exact tsum_congr fun n => h n _ hmeas

#print axioms sector_sum
#print axioms janossy_unique
end Paper2.Selection
end
