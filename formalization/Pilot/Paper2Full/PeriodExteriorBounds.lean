import Pilot.Paper2Full.RadialFourth
import Pilot.Paper2Full.RadialLocalField

/-!
# Repulsive factorial and pair bounds conditional on an exterior

Measurability and the unit bound on the one-body weight suffice uniformly
in every exterior configuration. The local count includes all multiplicities.
-/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ
  Paper2.Selection Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2400000
variable {d : ℕ}
section
variable {q : ℕ} {v : Space d → ℝ} {H : ℝ}

theorem exterior_small_test_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : Space d → ℝ≥0∞} (hu : Measurable u) (bu : ∀ x, u x ≤ 1)
    (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hh : 0 ≤ H)
    (hq : 2 ≤ q) (hQ : q ≤ 10) {F : (Fin q → Space d) → ℝ≥0∞} (hF : Measurable F)
    (hf : ∀ x, F x ≠ 0 → ∀ i j, i ≠ j → v (x i - x j) = 10*H) :
    (∫⁻ x, ordered q x.1 F x.2 ∂law μ (ENNReal.ofReal (exp H)) u (repulsion v)) ≤
      ∫⁻ y, F y ∂tuples μ q := by
  obtain ⟨hm,hsym,hk⟩ := repulsion_data hv hr
  refine (law_domination μ ENNReal.ofReal_ne_top hu hm hsym bu hk q hF).trans ?_
  have ht : (ENNReal.ofReal (exp H))^q ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ ht]
  refine lintegral_mono fun x => ?_
  by_cases hx : F x = 0
  · simp only [hx,mul_zero,le_refl]
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,by omega⟩
  have hij : i < j := by change (0:ℕ) < 1; decide
  rw [← mul_assoc]
  apply mul_le_of_le_one_left'
  refine (mul_le_mul' le_rfl (one_pair_le hk x hij)).trans ?_
  have he : 0 ≤ 10*H := by positivity
  simp only [repulsion,interaction,factor,hf x hx i j hij.ne,ENNReal.ofReal_ne_top,
    ENNReal.zero_ne_top,false_or,if_false,ENNReal.toReal_zero,zero_sub,ENNReal.toReal_ofReal he]
  rw [← ENNReal.ofReal_pow (exp_pos H).le,← ENNReal.ofReal_mul (pow_nonneg (exp_pos H).le q),
    ← Real.exp_nat_mul,← Real.exp_add,ENNReal.ofReal_le_one,Real.exp_le_one_iff]
  have hq' : (q:ℝ) ≤ 10 := by exact_mod_cast hQ
  linarith [mul_le_mul_of_nonneg_right hq' hh]

end

theorem exterior_factorial_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : Space d → ℝ≥0∞} (hu : Measurable u) (bu : ∀ x, u x ≤ 1)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H) {s : Set (Space d)} (hs : MeasurableSet s)
    (hsmall : ∀ x ∈ s, ∀ y ∈ s, v (x-y) = 10*H) {q : ℕ} (hq : 2 ≤ q) (hQ : q ≤ 10) :
    (∫⁻ x, ((localN s x.2).descFactorial q : ℝ≥0∞)
      ∂law μ (ENNReal.ofReal (exp H)) u (repulsion v)) ≤ (μ s)^q := by
  have he (x : Fin q → Space d) (hx : localTest s q x ≠ 0) (i j : Fin q) (_ : i ≠ j) :
      v (x i - x j) = 10*H := by
    have hmem : x ∈ Set.univ.pi (fun _ => s) := by
      by_contra hh'
      exact hx (Set.indicator_of_not_mem hh' _)
    exact hsmall _ (hmem i (mem_univ _)) _ (hmem j (mem_univ _))
  have h := exterior_small_test_bound μ hu bu hv hr hh hq hQ (localTest_meas hs q) he
  simp_rw [local_ordered] at h
  refine h.trans_eq ?_
  rw [localTest,lintegral_indicator_one (MeasurableSet.univ_pi fun _ => hs),tuples,Measure.pi_pi]
  simp

theorem exterior_fourth_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : Space d → ℝ≥0∞} (hu : Measurable u) (bu : ∀ x, u x ≤ 1)
    {v : Space d → ℝ} (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H) {s : Set (Space d)} (hs : MeasurableSet s)
    (hsmall : ∀ x ∈ s, ∀ y ∈ s, v (x-y) = 10*H) :
    (∫⁻ x, (localN s x.2:ℝ≥0∞)^4 ∂law μ (ENNReal.ofReal (exp H)) u (repulsion v)) ≤
      1 + 8*(μ s)^2 + 6*(μ s)^3 + (μ s)^4 := by
  let P := law μ (ENNReal.ofReal (exp H)) u (repulsion v)
  obtain ⟨hm,_,hk⟩ := repulsion_data hv hr
  haveI : IsProbabilityMeasure P := law_probability _ hu hm
    (partition_ne_top μ ENNReal.ofReal_ne_top bu hk)
  let f := fun (q : ℕ) (x : Box (Space d)) => ((localN s x.2).descFactorial q : ℝ≥0∞)
  have hb (q : ℕ) (h : 2 ≤ q) (h' : q ≤ 10) : (∫⁻ x, f q x ∂P) ≤ (μ s)^q :=
    exterior_factorial_bound μ hu bu hv hr hh hs hsmall h h'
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

theorem exterior_forbidden_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : Space d → ℝ≥0∞} (hu : Measurable u) (bu : ∀ x, u x ≤ 1) {v : Space d → ℝ}
    (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H) {F : (Fin 2 → Space d) → ℝ≥0∞} (hF : Measurable F)
    (hs : ∀ x, F x ≠ 0 → v (x 0 - x 1) = 10*H) :
    (∫⁻ x, ordered 2 x.1 F x.2 ∂law μ (ENNReal.ofReal (exp H)) u (repulsion v)) ≤
      ENNReal.ofReal (exp (-8*H)) * ∫⁻ y, F y ∂tuples μ 2 := by
  obtain ⟨hm,hsym,hk⟩ := repulsion_data hv hr
  refine (law_domination μ ENNReal.ofReal_ne_top hu hm hsym bu hk 2 hF).trans_eq ?_
  have ht : (ENNReal.ofReal (exp H))^2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ ht,← lintegral_const_mul _ hF]
  apply lintegral_congr
  intro x
  by_cases hx : F x = 0
  · simp only [hx,mul_zero]
  · rw [← mul_assoc,pair_value x hh (hs x hx)]

#print axioms exterior_small_test_bound
#print axioms exterior_factorial_bound
#print axioms exterior_fourth_bound
#print axioms exterior_forbidden_bound
end Paper2.Period
