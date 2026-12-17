import Pilot.Paper2Full.RadialMass

/-! A lower bound on the expected number of particles of the actual
ordered law, with no assumptions on the count distribution. -/
open MeasureTheory Paper2.FiniteGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {E : Type} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
  {K : E → E → ℝ≥0∞} {z : ℝ≥0∞}

theorem count_finite (hz : z ≠ ∞) (hm : Measurable (Function.uncurry K))
    (hs : ∀ x y, K x y = K y x) (hk : ∀ x y, K x y ≤ 1) :
    (∑' n : ℕ, (n:ℝ≥0∞) * countMass μ K z n) ≠ ∞ := by
  have h := domination μ hz (u:=fun _ => 1) measurable_const hm hs (fun _ => le_rfl) hk 1
    (F:=fun _ => 1) measurable_const
  simp only [ordered_card,Nat.descFactorial_one,pow_one,mul_one] at h
  rw [count_average]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hz ?_) h
  have hw (x : Fin 1 → E) : pairs K x ≤ 1 := by
    simpa only [weight,Finset.prod_const_one,one_mul] using
      weight_le_one (u:=fun _ => 1) (fun _ => le_rfl) hk x
  exact ne_top_of_le_ne_top (show (∫⁻ _x, (1:ℝ≥0∞) ∂tuples μ 1) ≠ ∞ by simp)
    (lintegral_mono hw)

omit [IsFiniteMeasure μ] in
theorem count_law (hm : Measurable (Function.uncurry K)) (z : ℝ≥0∞) :
    (∫⁻ x, (x.1:ℝ≥0∞) ∂law μ z (fun _ => 1) K) = ∑' n : ℕ, (n:ℝ≥0∞) * countMass μ K z n := by
  rw [count_average]
  exact law_integral μ z measurable_const hm (G:=fun n _ => (n:ℝ≥0∞)) (fun _ => measurable_const)

theorem count_log_bound (hm : Measurable (Function.uncurry K))
    (hs : ∀ x y, K x y = K y x) (hk : ∀ x y, K x y ≤ 1) (H : ℝ) :
    let z' := ENNReal.ofReal (exp H)
    let Z := partition μ z' (fun _ => 1) K
    log Z.toReal - (μ Set.univ).toReal ≤ H * (∫⁻ x, (x.1:ℝ≥0∞) ∂law μ z' (fun _ => 1) K).toReal := by
  intro z' Z
  have hz : z' ≠ ∞ := ENNReal.ofReal_ne_top
  have ht : Z ≠ ∞ := partition_ne_top μ hz (fun _ => le_rfl) hk
  have ho : Z ≠ 0 := (partition_pos μ z' (fun _ => 1) K).ne'
  have ht1 := count_total μ K z' ht
  have h1 := ht1.trans_ne ENNReal.one_ne_top
  have h2 := count_finite μ hz hm hs hk
  let p := fun n => (countMass μ K z' n).toReal
  have a1 (n : ℕ) : countMass μ K z' n ≠ ∞ := ne_top_of_le_ne_top h1 (ENNReal.le_tsum (f:=countMass μ K z') n)
  have a2 (n : ℕ) : (n:ℝ≥0∞) * countMass μ K z' n ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (a1 n)
  have mp : ∑' n, p n = 1 := by
    unfold p
    rw [← ENNReal.tsum_toReal_eq a1,ht1,ENNReal.toReal_one]
  have sn : Summable (fun n : ℕ => (n:ℝ) * p n) := by
    simpa only [p,ENNReal.toReal_mul,ENNReal.toReal_natCast] using ENNReal.summable_toReal h2
  rw [count_law μ hm,ENNReal.tsum_toReal_eq a2]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast]
  exact poisson_comparison (p:=p) (ENNReal.toReal_pos ho ht) (fun _ => ENNReal.toReal_nonneg)
    (ENNReal.summable_toReal h1) mp sn (real_count_bound μ K hk H)

#print axioms count_finite
#print axioms count_law
#print axioms count_log_bound
end Paper2.Selection
end
