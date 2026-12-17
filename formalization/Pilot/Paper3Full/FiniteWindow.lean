import Pilot.Paper3Full.PointProcessLine

open MeasureTheory Paper3.Line
noncomputable section
namespace Paper3.PointProcessLine
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The finite-window assertion in the release. Counts may be arbitrary naturals.
Only the prescribed one-bin, diagonal and off-diagonal moments are used. -/
theorem finite_moments {N : ℕ} (hN : 66 ≤ N) (X : Ω → ℕ → ℕ) (ρ : ℝ)
    (hfirst : ∀ i < N, HasMean μ (fun ω => (X ω i : ℝ)) (ρ/3))
    (hdiag : ∀ i < N, HasMean μ (fun ω => (X ω i : ℝ) * ((X ω i : ℝ)-1)) 0)
    (hpair : ∀ i h, 0 < h → i+h < N →
      HasMean μ (fun ω => (X ω i : ℝ) * (X ω (i+h) : ℝ)) (pair (ρ/3) h)) :
    36 * (∫ ω, (F N (wrap N (X ω)):ℝ) ∂μ) =
      N * P_poly (1-2*ρ) + 21630 * (1-(1-2*ρ))^2 ∧
    0 ≤ N * P_poly (1-2*ρ) + 21630 * (1-(1-2*ρ))^2 := by
  have hb : BinLaw μ N X (ρ/3) := by
    refine ⟨?_, hfirst, hpair⟩
    rw [ae_all_iff]
    intro i
    by_cases hi : i < N
    · have hf := hdiag i hi
      have hz := (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards with ω
        change 0 ≤ (X ω i : ℝ) * ((X ω i : ℝ)-1)
        cases X ω i with
        | zero => simp
        | succ n => push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n]) hf.1).mp hf.2
      filter_upwards [hz] with ω hω _
      change (X ω i : ℝ) * ((X ω i : ℝ)-1) = 0 at hω
      rcases mul_eq_zero.mp hω with he | he
      · have : X ω i = 0 := by exact_mod_cast he
        omega
      · have : X ω i = 1 := by exact_mod_cast sub_eq_zero.mp he
        omega
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hi h))
  have h := hb.certificate hN
  rw [show 1-6*(ρ/3) = 1-2*ρ by ring] at h
  exact h

/-- Both normalized and unnormalized quantitative bounds, using the release
convention that the one-dimensional critical intensity is half the normalized one. -/
theorem line_bounds :
    let η := sSup ((fun ρ : ℝ => ρ * volume.real (Metric.closedBall (0:ℝ) 1)) '' realizable)
    η/2 ≤ (1-delta_star)/2 ∧ (1-delta_star)/2 < 498248833196225 / 10^15 ∧
    η ≤ 1-delta_star ∧ 1-delta_star < 99649766639245 / 10^14 := by
  exact ⟨div_le_div_of_nonneg_right normalized_supremum (by norm_num), supremum.2.1,
    normalized_supremum, supremum.2.2.2⟩

#print axioms finite_moments
#print axioms line_bounds
end Paper3.PointProcessLine
