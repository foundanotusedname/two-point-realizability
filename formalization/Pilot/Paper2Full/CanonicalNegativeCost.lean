import Pilot.Paper2Full.CanonicalDeleteLaw
import Pilot.Paper2Full.WindowWeight

/-! We omit self-interactions inside the window. Exterior interactions are kept
in full. The ordered sample is injective almost everywhere for diffuse inputs. -/
open MeasureTheory Set Real Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1700000
variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E] {n : ℕ}

def negativeCost (q : E → E → ℝ≥0∞) (η ξ : Measure E) : ℝ≥0∞ :=
  ∫⁻ a, ((∫⁻ b, (if a = b then 0 else q a b) ∂ξ) + ∫⁻ b, q a b ∂η) ∂ξ

theorem negativeCost_tuple (q : E → E → ℝ≥0∞) (η : Measure E) (x : Fin n → E) :
    negativeCost q η (fill 0 x) = ∑ i, ((∑ j, if x i = x j then 0 else q (x i) (x j)) + ∫⁻ b, q (x i) b ∂η) := by
  simp only [negativeCost,fill,zero_add,lintegral_finset_sum_measure,lintegral_dirac]

theorem factor_upper {a b : ℝ≥0∞} : factor a b ≤ ENNReal.ofReal (exp b.toReal) := by
  unfold factor
  split_ifs
  · exact zero_le _
  · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (sub_le_self _ ENNReal.toReal_nonneg))

theorem product_exp_bound {ι : Type} [Fintype ι] (a b : ι → ℝ≥0∞)
    (hf : ∀ i, a i ≤ ENNReal.ofReal (exp (b i).toReal)) (ht : (∑ i, b i) ≠ ∞) :
    (∏ i, a i) ≤ ENNReal.ofReal (exp (∑ i, b i).toReal) := by
  have hb := ENNReal.sum_ne_top.mp ht
  rw [ENNReal.toReal_sum hb,Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact Finset.prod_le_prod' (fun i _ => hf i)

theorem weight_cost_bound (p q : E → E → ℝ≥0∞) (η : Measure E) (x : Fin n → E)
    (hx : Function.Injective x) {T : ℝ} (ht : negativeCost q η (fill 0 x) ≤ ENNReal.ofReal T) (hT : 0 ≤ T) :
    weight (field p q η) (interaction p q) x ≤ ENNReal.ofReal (exp T) := by
  let A (i : Fin n) := ∫⁻ b, q (x i) b ∂η
  let B (i : Fin n) := ∑ j, if x i = x j then 0 else q (x i) (x j)
  have he : (∑ i, A i) + (∑ i, B i) ≤ ENNReal.ofReal T := by
    rw [negativeCost_tuple,Finset.sum_add_distrib,add_comm] at ht
    exact ht
  have hf := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  have ha := product_exp_bound (fun i => field p q η (x i)) A (fun _ => factor_upper) hf.1
  have hb : pairs (interaction p q) x ≤ ENNReal.ofReal (exp (∑ i, B i).toReal) := by
    unfold pairs
    refine product_exp_bound _ B ?_ hf.2
    intro i
    refine product_exp_bound _ (fun j => if x i = x j then 0 else q (x i) (x j)) ?_
      (ENNReal.sum_ne_top.mp hf.2 i (Finset.mem_univ _))
    intro j
    by_cases hij : i < j
    · simp only [if_pos hij,if_neg (show x i ≠ x j from fun e => hij.ne (hx e))]
      exact factor_upper
    · rw [if_neg hij]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr ENNReal.toReal_nonneg)
  unfold weight
  refine (mul_le_mul' ha hb).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,← ENNReal.toReal_add hf.1 hf.2]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hT)

#print axioms negativeCost_tuple
#print axioms factor_upper
#print axioms product_exp_bound
#print axioms weight_cost_bound
end Paper2.Canonical
end
