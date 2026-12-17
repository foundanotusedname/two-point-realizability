import Pilot.Paper2Full.RadialForbidden

/-! A bound for higher factorial moment tests on a small set. It is
enough to retain a single repulsive pair for orders two through four. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1600000
variable {d q : ℕ} {v : Space d → ℝ} {H : ℝ}

theorem one_pair_le {E : Type} {K : E → E → ℝ≥0∞} (hk : ∀ x y, K x y ≤ 1)
    (x : Fin q → E) {i j : Fin q} (hij : i < j) : pairs K x ≤ K (x i) (x j) := by
  let w := fun a b : Fin q => if a < b then K (x a) (x b) else 1
  have h (a b : Fin q) : w a b ≤ 1 := by
    unfold w
    split_ifs
    · exact hk _ _
    · exact le_rfl
  have hp (a : Fin q) : (∏ b, w a b) ≤ 1 := Finset.prod_le_one' fun b _ => h a b
  change (∏ a, ∏ b, w a b) ≤ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (mul_le_of_le_one_right' (Finset.prod_le_one' fun a _ => hp a)).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  refine (mul_le_of_le_one_right' (Finset.prod_le_one' fun b _ => h i b)).trans_eq ?_
  exact if_pos hij

theorem small_test_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) (hh : 0 ≤ H)
    (hq : 2 ≤ q) (hQ : q ≤ 10) {F : (Fin q → Space d) → ℝ≥0∞} (hF : Measurable F)
    (hf : ∀ x, F x ≠ 0 → ∀ i j, i ≠ j → v (x i - x j) = 10*H) :
    (∫⁻ x, ordered q x.1 F x.2 ∂law μ (ENNReal.ofReal (exp H)) (fun _ => 1) (repulsion v)) ≤
      ∫⁻ y, F y ∂tuples μ q := by
  obtain ⟨hm,hsym,hk⟩ := repulsion_data hv hr
  refine (law_domination μ ENNReal.ofReal_ne_top measurable_const hm hsym (fun _ => le_rfl) hk q hF).trans ?_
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

#print axioms one_pair_le
#print axioms small_test_bound
end Paper2.Selection
end
