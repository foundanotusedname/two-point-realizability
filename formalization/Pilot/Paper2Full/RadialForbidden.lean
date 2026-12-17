import Pilot.Paper2Full.RadialSequence
import Pilot.Paper2Full.WindowWeight

/-! Repulsion bound on the actual ordered pair statistic. The estimate
applies to every nonnegative measurable test supported on the bad distances. -/
open Set Metric MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ Paper2.WindowGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1300000
variable {d : ℕ}

def repulsion (v : Space d → ℝ) :=
  interaction (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0)

theorem repulsion_data {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y) :
    Measurable (Function.uncurry (repulsion v)) ∧
    (∀ x y, repulsion v x y = repulsion v y x) ∧ ∀ x y, repulsion v x y ≤ 1 := by
  refine ⟨factor_meas.comp (((hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).prodMk
    measurable_const),?_,?_⟩
  · intro x y
    change factor (ENNReal.ofReal (v (x-y))) 0 = factor (ENNReal.ofReal (v (y-x))) 0
    rw [hr (x-y) (y-x) (norm_sub_rev _ _)]
  · intro x y
    simp only [repulsion,interaction,factor,ENNReal.ofReal_ne_top,ENNReal.zero_ne_top,false_or,if_false,
      ENNReal.toReal_zero,zero_sub]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))

theorem pair_value {v : Space d → ℝ} (x : Fin 2 → Space d) {H : ℝ} (hh : 0 ≤ H)
    (hp : v (x 0 - x 1) = 10*H) :
    (ENNReal.ofReal (exp H))^2 * pairs (repulsion v) x = ENNReal.ofReal (exp (-8*H)) := by
  have he : 0 ≤ 10*H := by positivity
  have hpair : pairs (repulsion v) x = repulsion v (x 0) (x 1) := by
    simp [pairs, Fin.prod_univ_two]
  rw [hpair]
  simp only [repulsion,interaction,factor,hp,ENNReal.ofReal_ne_top,ENNReal.zero_ne_top,false_or,
    if_false,ENNReal.toReal_zero,zero_sub,ENNReal.toReal_ofReal he]
  rw [← ENNReal.ofReal_pow (exp_pos H).le,← ENNReal.ofReal_mul (sq_nonneg _),
    sq,← exp_add,← exp_add,show H+H + -(10*H) = -8*H by ring]

theorem forbidden_pair_bound (μ : Measure (Space d)) [IsFiniteMeasure μ] {v : Space d → ℝ}
    (hv : Continuous v) (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    {H : ℝ} (hh : 0 ≤ H) {F : (Fin 2 → Space d) → ℝ≥0∞} (hF : Measurable F)
    (hs : ∀ x, F x ≠ 0 → v (x 0 - x 1) = 10*H) :
    (∫⁻ x, ordered 2 x.1 F x.2 ∂law μ (ENNReal.ofReal (exp H)) (fun _ => 1) (repulsion v)) ≤
      ENNReal.ofReal (exp (-8*H)) * ∫⁻ y, F y ∂tuples μ 2 := by
  obtain ⟨hm,hsym,hk⟩ := repulsion_data hv hr
  refine (law_domination μ ENNReal.ofReal_ne_top measurable_const hm hsym (fun _ => le_rfl) hk 2 hF).trans_eq ?_
  have ht : (ENNReal.ofReal (exp H))^2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ ht,← lintegral_const_mul _ hF]
  apply lintegral_congr
  intro x
  by_cases hx : F x = 0
  · simp only [hx,mul_zero]
  · rw [← mul_assoc,pair_value x hh (hs x hx)]

#print axioms repulsion_data
#print axioms pair_value
#print axioms forbidden_pair_bound
end Paper2.Selection
end
