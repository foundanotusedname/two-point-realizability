import Pilot.Paper2Full.CanonicalDeleteLaw
import Pilot.Paper2Full.CanonicalHardcore

/-! Internal forbidden pairs have zero conditional expectation at every count.
The distribution of the count is arbitrary. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1200000
variable {d : ℕ} {p q : Space d → ℝ≥0∞} {s : Set (Space d)}

theorem restricted_pairs (hs : MeasurableSet s) (ξ : Measure (Space d)) (p : Space d → ℝ≥0∞) :
    factorialTwo ξ (forbidden p s) =
    factorialTwo (ξ.restrict s) (fun a b => if p (a-b) = ∞ then 1 else 0) := by
  unfold factorialTwo
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha,← lintegral_indicator hs]
    apply lintegral_congr
    intro b
    by_cases hb : b ∈ s <;> simp [forbidden,ha,hb]
  · simp [forbidden,ha]

theorem forbidden_count_zero (hp : Measurable p) (hq : Measurable q) (hs : ∀ a, p (-a) = p a)
    {μ : Measure (Space d)} (η : Measure (Space d)) [SFinite η] (n : ℕ)
    (ht : countZ μ (field (fun a b => p (a-b)) (fun a b => q (a-b)) η)
      (interaction (fun a b => p (a-b)) (fun a b => q (a-b))) n ≠ ∞) :
    (∫⁻ x, factorialTwo (fill 0 x) (fun a b => if p (a-b) = ∞ then 1 else 0)
      ∂countLaw μ (field (fun a b => p (a-b)) (fun a b => q (a-b)) η)
        (interaction (fun a b => p (a-b)) (fun a b => q (a-b))) n) = 0 := by
  let A := fun a b : Space d => p (a-b)
  let B := fun a b : Space d => q (a-b)
  have hA : Measurable (Function.uncurry A) := hp.comp (measurable_fst.sub measurable_snd)
  have hB : Measurable (Function.uncurry B) := hq.comp (measurable_fst.sub measurable_snd)
  have hu : Measurable (field A B η) :=
    factor_meas.comp ((hA.lintegral_prod_right (ν:=η)).prodMk (hB.lintegral_prod_right (ν:=η)))
  have hK : Measurable (Function.uncurry (interaction A B)) := factor_meas.comp (hA.prodMk hB)
  have he (a b) : A a b = A b a := by simpa only [A,neg_sub] using hs (b-a)
  rw [count_test hu hK ht]
  suffices (∫⁻ x, weight (field A B η) (interaction A B) x *
      factorialTwo (fill 0 x) (fun a b => if p (a-b) = ∞ then 1 else 0) ∂tuples μ n) = 0 by
    rw [this,mul_zero]
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) lintegral_zero
  refine ae_of_all _ fun x => ?_
  by_cases hx : weight (field A B η) (interaction A B) x = 0
  · exact (congrArg (fun t : ℝ≥0∞ => t * factorialTwo (fill 0 x)
      (fun a b => if p (a-b) = ∞ then 1 else 0)) hx).trans (zero_mul _)
  · exact (congrArg (fun t : ℝ≥0∞ => weight (field A B η) (interaction A B) x * t)
      (tuple_forbidden_zero he hx)).trans (mul_zero _)

#print axioms restricted_pairs
#print axioms forbidden_count_zero
end Paper2.Canonical
end
