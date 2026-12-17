import Pilot.Paper2Full.PeriodBoxes

/-!
# Choosing a side length for a finite list of observations

Both the edge estimate and the interior bias in `choose_array` become small
for all sufficiently large side lengths. Their constants are independent of
the number of cells.
-/

open MeasureTheory Filter Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1400000

variable {d ι : Type} [Fintype d] [Fintype ι]

/-- The missing mass of the inner cube is precisely the boundary fraction. -/
theorem strip_complement {t : ℝ} (ht : 0 ≤ t) :
    volume.real (Icc (0 : d → ℝ) 1 \ safe d t) = 1 - volume.real (safe d t) := by
  have hs : safe d t ⊆ Icc (0 : d → ℝ) 1 := by
    intro x hx
    exact ⟨fun i => ht.trans (hx.1 i), fun i => (hx.2 i).trans (sub_le_self _ ht)⟩
  have hvol : volume (Icc (0 : d → ℝ) 1) = 1 := by rw [Real.volume_Icc_pi]; simp
  rw [measureReal_diff hs measurableSet_Icc (by rw [hvol]; exact ENNReal.one_ne_top),
    measureReal_def, hvol, ENNReal.toReal_one]

/-- All the weighted strip errors go to zero at once. -/
theorem small_strips (d : Type) [Fintype d] {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (D : ℝ) (b : ι → ℝ) : ∀ᶠ a : ℝ in atTop, 4*r < a ∧
      (Fintype.card ι : ℝ) * ((volume.restrict (Icc (0 : d → ℝ) 1 \ safe d (2*r/a))).real
        univ * D) ≤ ε/2 ∧
      ∀ i, |(volume.restrict (safe d (2*r/a))).real univ * b i - b i| ≤ ε := by
  let S (a : ℝ) := volume.real (Icc (0 : d → ℝ) 1 \ safe d (2*r/a))
  have he (c : ℝ) (hc : 0 ≤ c) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ a : ℝ in atTop, S a * c ≤ δ := by
    filter_upwards [eventually_gt_atTop (4*r),
      eventually_ge_atTop (4 * (Fintype.card d : ℝ) * r * c / δ)] with a ha hb
    have hp : 0 < a := by linarith
    apply (mul_le_mul_of_nonneg_right (strip_bound (d := d) hr ha) hc).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm δ]
    exact (div_le_iff₀ hδ).mp hb
  have hall : ∀ᶠ a in atTop, ∀ i, S a * |b i| ≤ ε :=
    eventually_all.mpr fun i => he _ (abs_nonneg _) ε hε
  filter_upwards [eventually_gt_atTop (4*r), he (Fintype.card ι * |D|) (by positivity)
    (ε/2) (half_pos hε), hall] with a ha hD hb
  have hp : 0 < a := by linarith
  have hs : 0 ≤ S a := ENNReal.toReal_nonneg
  refine ⟨ha, ?_, fun i => ?_⟩
  · rw [measureReal_restrict_apply_univ]
    change (Fintype.card ι : ℝ) * (S a * D) ≤ _
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self D) hs)
      (Nat.cast_nonneg _)).trans (by rw [mul_left_comm]; exact hD)
  rw [measureReal_restrict_apply_univ, ← sub_one_mul, abs_mul, abs_sub_comm,
    ← strip_complement (by positivity : 0 ≤ 2*r/a), abs_of_nonneg hs]
  exact hb i

#print axioms strip_complement
#print axioms small_strips

end Paper2.Period
