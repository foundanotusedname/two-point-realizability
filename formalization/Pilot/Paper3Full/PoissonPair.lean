import Pilot.Paper3Full.PoissonSpatial

/-! Ordered two-point insertion on the random point table. The second index
runs through exactly those occurrences other than the first one. -/
open MeasureTheory ProbabilityTheory Paper3.PoissonSample Paper3.PoissonInsertion
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonSpatial
variable {E : Type} [MeasurableSpace E]

def removeOne (g : (n : ℕ) → E × (Fin n → E) → ℝ≥0∞) : (n : ℕ) → (Fin n → E) → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => ∑ i, g n (x i,rest i x)

theorem removeOne_meas (g : (n : ℕ) → E × (Fin n → E) → ℝ≥0∞)
    (hg : ∀ n, Measurable (g n)) (n : ℕ) : Measurable (removeOne g n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    apply Finset.measurable_sum
    intro i _
    have hm : Measurable (fun x : Fin (n+1) → E => (x i,rest i x)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_lambda _ fun j =>
        measurable_pi_apply (i.succAbove j))
    exact (hg n).comp hm

variable (μ : Measure E) [IsProbabilityMeasure μ]

theorem ordered_insertion (r : ℝ≥0) (g : (n : ℕ) → E × (Fin n → E) → ℝ≥0∞)
    (hg : ∀ n, Measurable (g n)) :
    (∫⁻ z, removeOne g z.1 z.2 ∂law μ r) = (r : ℝ≥0∞) *
      ∫⁻ a, ∫⁻ z, g z.1 (a,z.2) ∂law μ r ∂μ := by
  let f := fun (n : ℕ) (a : E) => ∫⁻ y, g n (a,y) ∂iid μ n
  have hm (n : ℕ) : Measurable (f n) := (hg n).lintegral_prod_right' (ν:=iid μ n)
  have hz : (∫⁻ x, removeOne g 0 x ∂iid μ 0) = 0 := by simp [removeOne]
  refine (expectation μ r (f:=fun z => removeOne g z.1 z.2) (removeOne_meas g hg)).trans ?_
  refine (poisson_insert r (fun n => ∫⁻ x, removeOne g n x ∂iid μ n)
    (fun n => ∫⁻ a, f n a ∂μ) hz (fun n => remove_sum μ (g n) (hg n))).trans ?_
  apply congrArg (fun z : ℝ≥0∞ => (r : ℝ≥0∞) * z)
  refine (poisson_swap μ r f hm).symm.trans ?_
  apply lintegral_congr
  intro a
  refine (expectation μ r (f:=fun z => g z.1 (a,z.2)) ?_).symm
  intro n
  have hn : Measurable (fun x : Fin n → E => (a,x)) := measurable_const.prodMk measurable_id
  exact (hg n).comp hn

variable (F : E → E → Multiset E → ℝ≥0∞)

def nextPoint (n : ℕ) (z : E × (Fin n → E)) := sumRemoved (F z.1) n z.2

def pairTest (n : ℕ) (z : E × E × (Fin n → E)) := F z.1 z.2.1 (cloud z.2.2)

theorem next_meas (hF : ∀ n, Measurable (pairTest F n)) (n : ℕ) :
    Measurable (nextPoint F n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    change Measurable (fun p : E × (Fin (n+1) → E) => ∑ i, F p.1 (p.2 i) (cloud (rest i p.2)))
    apply Finset.measurable_sum
    intro i _
    have hm : Measurable (fun x : Fin (n+1) → E => (x i,rest i x)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_lambda _ fun j =>
        measurable_pi_apply (i.succAbove j))
    exact (hF n).comp (measurable_fst.prodMk (hm.comp measurable_snd))

theorem spatial_mecke_two (r : ℝ≥0) (hF : ∀ n, Measurable (pairTest F n)) :
    (∫⁻ z, removeOne (nextPoint F) z.1 z.2 ∂law μ r) = (r : ℝ≥0∞)^2 *
      ∫⁻ a, ∫⁻ b, ∫⁻ z, F a b (cloud z.2) ∂law μ r ∂μ ∂μ := by
  have h (a : E) (n : ℕ) : Measurable (test (F a) n) := by
    have hm : Measurable (fun y : E × (Fin n → E) => (a,y)) := measurable_const.prodMk measurable_id
    exact (hF n).comp hm
  rw [ordered_insertion μ r _ (next_meas F hF),sq,mul_assoc]
  apply congrArg (fun z : ℝ≥0∞ => (r : ℝ≥0∞) * z)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_congr fun a => spatial_mecke μ (F a) r (h a)

#print axioms removeOne_meas
#print axioms ordered_insertion
#print axioms next_meas
#print axioms spatial_mecke_two
end Paper3.PoissonSpatial
end
