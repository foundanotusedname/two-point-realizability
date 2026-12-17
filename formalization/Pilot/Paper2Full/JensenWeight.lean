import Pilot.Paper2Full.GibbsEnergy
import Pilot.Paper2Full.WindowWeight

/-! Paper 2, eq:jensen. Convert the product over unordered pairs to the
exponential of the sum counting ordered distinct pairs with factor one half.
Exceptional values of infinite energy are excluded only almost everywhere. -/
open MeasureTheory Real Paper2.FiniteGNZ Paper2.Insertion
open scoped ENNReal
noncomputable section
namespace Paper2.WindowGNZ
set_option maxHeartbeats 1000000
variable {E : Type} {n : ℕ}

theorem unordered_energy (V : E × E → ℝ) (hs : ∀ a b, V (a,b) = V (b,a))
    (H : E → ℝ) (x : Fin n → E) :
    energy V H x = (∑ i, H (x i)) + ∑ i, ∑ j, if i < j then V (x i,x j) else 0 := by
  let f := fun i j => if i < j then V (x i,x j) else 0
  have row (i : Fin n) : (∑ j ∈ Finset.univ.erase i, V (x i,x j)) =
      ∑ j, (f i j + f j i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),show f i i + f i i = 0 by simp [f],add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h|h
    · simp [f,h,not_lt.mpr h.le,hs (x j) (x i)]
    · simp [f,h,not_lt.mpr h.le]
  unfold energy
  simp_rw [row,Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from Finset.sum_comm]
  dsimp only [f]
  ring

theorem exp_product {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    (∏ i ∈ s, ENNReal.ofReal (exp (-g i))) = ENNReal.ofReal (exp (-(∑ i ∈ s, g i))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos (-g i)).le),← Real.exp_sum,
    Finset.sum_neg_distrib]

theorem weight_exp {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    {V : E × E → ℝ} {H : E → ℝ} (hs : ∀ a b, V (a,b) = V (b,a)) (x : Fin n → E)
    (hu : ∀ i, u (x i) = ENNReal.ofReal (exp (-H (x i))))
    (hp : ∀ i j, i < j → K (x i) (x j) = ENNReal.ofReal (exp (-V (x i,x j)))) :
    weight u K x = ENNReal.ofReal (exp (-energy V H x)) := by
  let f := fun i j => if i < j then V (x i,x j) else 0
  have pair (i j : Fin n) : (if i < j then K (x i) (x j) else 1) =
      ENNReal.ofReal (exp (-f i j)) := by
    by_cases h : i < j
    · simp only [f,if_pos h,hp i j h]
    · simp [f,h]
  unfold weight pairs
  simp_rw [hu,pair,exp_product]
  rw [unordered_energy V hs H x,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

variable [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]

theorem weight_exp_ae {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    {V : E × E → ℝ} {H : E → ℝ} (hs : ∀ a b, V (a,b) = V (b,a))
    (hu : ∀ᵐ x ∂ν, u x = ENNReal.ofReal (exp (-H x)))
    (hp : ∀ᵐ y ∂ν.prod ν, K y.1 y.2 = ENNReal.ofReal (exp (-V y))) (n : ℕ) :
    ∀ᵐ x ∂particles ν n, weight u K x = ENNReal.ofReal (exp (-energy V H x)) := by
  have hu' : ∀ᵐ x ∂particles ν n, ∀ i, u (x i) = ENNReal.ofReal (exp (-H (x i))) := by
    refine ae_all_iff.mpr fun i => ?_
    have h := coord_preserving ν i
    exact h.quasiMeasurePreserving.ae hu
  have hp' : ∀ᵐ x ∂particles ν n, ∀ i j, i < j →
      K (x i) (x j) = ENNReal.ofReal (exp (-V (x i,x j))) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i < j
    · have h' := pair_preserving ν i j h.ne
      filter_upwards [h'.quasiMeasurePreserving.ae hp] with x hx using fun _ => hx
    · exact ae_of_all _ fun _ hij => (h hij).elim
  filter_upwards [hu',hp'] with x h1 h2 using weight_exp hs x h1 h2

#print axioms unordered_energy
#print axioms exp_product
#print axioms weight_exp
#print axioms weight_exp_ae
end Paper2.WindowGNZ
end
