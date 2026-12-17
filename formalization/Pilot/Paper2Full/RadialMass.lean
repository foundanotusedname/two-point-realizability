import Pilot.Paper2Full.FiniteGNZ
import Pilot.Paper2Full.RadialCount

/-! Count masses of the finite ordered grand canonical law. -/
open MeasureTheory Paper2.FiniteGNZ Real
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1400000
variable {E : Type} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
  (K : E → E → ℝ≥0∞) (z : ℝ≥0∞)

def stratum (n : ℕ) := coeff z n * ∫⁻ x, weight (fun _ => 1) K x ∂tuples μ n

def countMass (n : ℕ) := (partition μ z (fun _ => 1) K)⁻¹ * stratum μ K z n

omit [IsFiniteMeasure μ] in
theorem count_total (ht : partition μ z (fun _ => 1) K ≠ ∞) :
    ∑' n, countMass μ K z n = 1 := by
  unfold countMass
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.inv_mul_cancel (partition_pos μ z (fun _ => 1) K).ne' ht

omit [IsFiniteMeasure μ] in
theorem count_average :
    ∑' n : ℕ, (n:ℝ≥0∞) * countMass μ K z n = Paper2.FiniteGNZ.average μ z (fun _ => 1) K (fun n _ => (n:ℝ≥0∞)) := by
  unfold Paper2.FiniteGNZ.average
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  unfold countMass stratum
  rw [lintegral_mul_const' _ _ (ENNReal.natCast_ne_top n)]
  ac_rfl

theorem stratum_le (hk : ∀ x y, K x y ≤ 1) (n : ℕ) :
    stratum μ K z n ≤ coeff z n * (μ Set.univ)^n := by
  unfold stratum
  apply mul_le_mul' le_rfl
  refine (lintegral_mono (g:=fun _ => 1) (fun x => weight_le_one (fun _ => le_rfl) hk x)).trans_eq ?_
  simp [tuples,Measure.pi_univ]

theorem real_count_bound (hk : ∀ x y, K x y ≤ 1) (H : ℝ) (n : ℕ) :
    let z' := ENNReal.ofReal (exp H)
    let Z := partition μ z' (fun _ => 1) K
    Z.toReal * (countMass μ K z' n).toReal ≤ exp (H*n) * ((μ Set.univ).toReal^n / n.factorial) := by
  intro z' Z
  have hz : z' ≠ ∞ := ENNReal.ofReal_ne_top
  have ht : Z ≠ ∞ := partition_ne_top μ hz (fun _ => le_rfl) hk
  have ho : Z ≠ 0 := (partition_pos μ z' (fun _ => 1) K).ne'
  have hfin : coeff z' n * (μ Set.univ)^n ≠ ∞ := by
    rw [coeff,div_eq_mul_inv]
    have h0 : (n.factorial:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hz) (ENNReal.inv_ne_top.mpr h0))
      (ENNReal.pow_ne_top (measure_ne_top _ _))
  rw [← ENNReal.toReal_mul,countMass,ENNReal.mul_inv_cancel_left ho ht]
  refine (ENNReal.toReal_mono hfin (stratum_le μ K z' hk n)).trans_eq ?_
  rw [coeff,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,show z'.toReal = exp H from ENNReal.toReal_ofReal (exp_pos H).le,
    mul_comm H,Real.exp_nat_mul]
  ring

#print axioms count_total
#print axioms count_average
#print axioms stratum_le
#print axioms real_count_bound
end Paper2.Selection
end
