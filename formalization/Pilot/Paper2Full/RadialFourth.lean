import Pilot.Paper2Full.RadialSmall
import Pilot.Paper2Full.RadialLocalCount

/-! Factorial moments of the actual local count in a small cell. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
variable {d : ℕ}
set_option maxHeartbeats 1400000

theorem local_factorial_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H) {s : Set (Space d)} (hs : MeasurableSet s)
    (hsmall : ∀ x ∈ s, ∀ y ∈ s, v (x-y) = 10*H) {q : ℕ} (hq : 2 ≤ q) (hQ : q ≤ 10) :
    (∫⁻ x, ((localN s x.2).descFactorial q : ℝ≥0∞)
      ∂law μ (ENNReal.ofReal (exp H)) (fun _ => 1) (repulsion v)) ≤ (μ s)^q := by
  have he (x : Fin q → Space d) (hx : localTest s q x ≠ 0) (i j : Fin q) (_ : i ≠ j) :
      v (x i - x j) = 10*H := by
    have hmem : x ∈ Set.univ.pi (fun _ => s) := by
      by_contra hh'
      exact hx (Set.indicator_of_not_mem hh' _)
    exact hsmall _ (hmem i (mem_univ _)) _ (hmem j (mem_univ _))
  have h := small_test_bound μ hv hr hh hq hQ (localTest_meas hs q) he
  simp_rw [local_ordered] at h
  refine h.trans_eq ?_
  rw [localTest,lintegral_indicator_one (MeasurableSet.univ_pi fun _ => hs),tuples,Measure.pi_pi]
  simp

theorem fourth_count (n : ℕ) :
    n^4 ≤ 1 + 8*n.descFactorial 2 + 6*n.descFactorial 3 + n.descFactorial 4 := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n+4 =>
    simp only [Nat.succ_descFactorial_succ,Nat.descFactorial_zero]
    ring_nf
    omega

theorem local_fourth_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H) {s : Set (Space d)} (hs : MeasurableSet s)
    (hsmall : ∀ x ∈ s, ∀ y ∈ s, v (x-y) = 10*H) :
    (∫⁻ x, (localN s x.2:ℝ≥0∞)^4 ∂law μ (ENNReal.ofReal (exp H)) (fun _ => 1) (repulsion v)) ≤
      1 + 8*(μ s)^2 + 6*(μ s)^3 + (μ s)^4 := by
  let P := law μ (ENNReal.ofReal (exp H)) (fun _ => 1) (repulsion v)
  obtain ⟨hm,_,hk⟩ := repulsion_data hv hr
  haveI : IsProbabilityMeasure P := law_probability _ measurable_const hm
    (partition_ne_top μ ENNReal.ofReal_ne_top (fun _ => le_rfl) hk)
  let f := fun (q : ℕ) (x : Box (Space d)) => ((localN s x.2).descFactorial q : ℝ≥0∞)
  have hb (q : ℕ) (h : 2 ≤ q) (h' : q ≤ 10) : (∫⁻ x, f q x ∂P) ≤ (μ s)^q :=
    local_factorial_bound μ hv hr hh hs hsmall h h'
  change (∫⁻ x, (localN s x.2:ℝ≥0∞)^4 ∂P) ≤ _
  have mf (q : ℕ) : Measurable (f q) := by
    have h := test_meas (G:=fun n x => ordered q n (localTest s q) x)
      (fun n => ordered_section_meas q n (localTest_meas hs q))
    simp_rw [local_ordered] at h
    exact h
  have h2 := hb 2 le_rfl (by decide)
  have h3 := hb 3 (by decide) (by decide)
  have h4 := hb 4 (by decide) (by decide)
  calc
    _ ≤ ∫⁻ x, 1 + 8*f 2 x + 6*f 3 x + f 4 x ∂P := by
      apply lintegral_mono
      intro x
      unfold f
      have cast_bound : ∀ a b : ℕ, a ≤ b → (a:ℝ≥0∞) ≤ (b:ℝ≥0∞) :=
        fun a b h => Nat.cast_le.mpr h
      have hpoint := cast_bound _ _ (fourth_count (localN s x.2))
      push_cast at hpoint
      exact hpoint
    _ ≤ _ := by
      rw [lintegral_add_right _ (mf 4),lintegral_add_right _ ((show Measurable (fun _ : Box (Space d) => (6:ℝ≥0∞)) from measurable_const).mul (mf 3)),
        lintegral_add_right _ ((show Measurable (fun _ : Box (Space d) => (8:ℝ≥0∞)) from measurable_const).mul (mf 2)),lintegral_const,measure_univ,mul_one,lintegral_const_mul' _ _ (by norm_num : (8:ℝ≥0∞) ≠ ∞),
        lintegral_const_mul' _ _ (by norm_num : (6:ℝ≥0∞) ≠ ∞)]
      exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl h2)) (mul_le_mul' le_rfl h3)) h4

#print axioms local_factorial_bound
#print axioms fourth_count
#print axioms local_fourth_bound
end Paper2.Selection
end
