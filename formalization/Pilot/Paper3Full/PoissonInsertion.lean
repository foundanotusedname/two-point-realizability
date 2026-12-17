import Pilot.Paper3Full.PoissonWindow

/-! Spatial Poisson insertion in a finite window with an arbitrary mark law.
All sums count occurrences, including repeated marks. Tests are measurable on
one point times each finite tuple space, with no integrability restriction. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Paper3.PoissonInsertion
variable {E : Type*} {n : ℕ}

def cloud (x : Fin n → E) : Multiset E := ∑ i, {x i}

def rest (i : Fin (n+1)) (x : Fin (n+1) → E) : Fin n → E := fun j => x (i.succAbove j)

theorem cloud_split (i : Fin (n+1)) (x : Fin (n+1) → E) :
    cloud x = {x i} + cloud (rest i x) := by
  exact i.sum_univ_succAbove (fun j => ({x j} : Multiset E))

theorem cloud_card (x : Fin n → E) : (cloud x).card = n := by
  induction n with
  | zero => simp [cloud]
  | succ n ih => rw [cloud_split 0,Multiset.card_add,Multiset.card_singleton,ih,Nat.add_comm]

variable [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

abbrev iid (μ : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

theorem remove_preserving (i : Fin (n+1)) :
    MeasurePreserving (fun x : Fin (n+1) → E => (x i, rest i x)) (iid μ (n+1)) (μ.prod (iid μ n)) :=
  measurePreserving_piFinSuccAbove (α := fun _ => E) (fun _ => μ) i

theorem remove_integral (i : Fin (n+1)) (G : E × (Fin n → E) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, G (x i, rest i x) ∂iid μ (n+1)) = ∫⁻ a, ∫⁻ y, G (a,y) ∂iid μ n ∂μ := by
  exact ((remove_preserving μ i).lintegral_comp hG).trans (lintegral_prod G hG.aemeasurable)

theorem remove_sum (G : E × (Fin n → E) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, ∑ i : Fin (n+1), G (x i, rest i x) ∂iid μ (n+1)) =
      (↑(n+1) : ℝ≥0∞) * ∫⁻ a, ∫⁻ y, G (a,y) ∂iid μ n ∂μ := by
  have hm (i : Fin (n+1)) : Measurable (fun x => G (x i, rest i x)) :=
    hG.comp (remove_preserving μ i).measurable
  rw [lintegral_finset_sum _ (fun i _ => hm i)]
  simp only [remove_integral μ _ G hG,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

variable (F : E → Multiset E → ℝ≥0∞)

def test (F : E → Multiset E → ℝ≥0∞) (n : ℕ) (z : E × (Fin n → E)) := F z.1 (cloud z.2)

def sumRemoved (F : E → Multiset E → ℝ≥0∞) : (k : ℕ) → (Fin k → E) → ℝ≥0∞
  | 0, _ => 0
  | _+1, x => ∑ i, F (x i) (cloud (rest i x))

theorem fixed_count (n : ℕ) (hF : Measurable (test F n)) :
    (∫⁻ x, sumRemoved F (n+1) x ∂iid μ (n+1)) =
      (↑(n+1) : ℝ≥0∞) * ∫⁻ a, ∫⁻ y, F a (cloud y) ∂iid μ n ∂μ :=
  remove_sum μ (test F n) hF

theorem mass_shift (r : ℝ≥0) (k : ℕ) :
    poissonPMF r (k+1) * (↑(k+1) : ℝ≥0∞) = (r : ℝ≥0∞) * poissonPMF r k := by
  have h := congrArg ENNReal.ofReal (PoissonWindow.mass_shift r k)
  rw [ENNReal.ofReal_mul poissonPMFReal_nonneg,ENNReal.ofReal_mul r.coe_nonneg,
    ENNReal.ofReal_coe_nnreal] at h
  rw [← Nat.cast_succ,ENNReal.ofReal_natCast] at h
  exact h

theorem poisson_average (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    (∫⁻ k, g k ∂poissonMeasure r) = ∑' k, poissonPMF r k * g k := by
  rw [lintegral_countable']
  refine tsum_congr fun k => ?_
  rw [poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),mul_comm]

omit [IsProbabilityMeasure μ] in
theorem poisson_swap (r : ℝ≥0) (f : ℕ → E → ℝ≥0∞) (hm : ∀ n, Measurable (f n)) :
    (∫⁻ a, ∫⁻ n, f n a ∂poissonMeasure r ∂μ) =
      ∑' n, poissonPMF r n * ∫⁻ a, f n a ∂μ := by
  have he (a : E) := poisson_average r (fun n => f n a)
  simp_rw [he]
  have hm' (n : ℕ) : Measurable (fun a => poissonPMF r n * f n a) := measurable_const.mul (hm n)
  rw [lintegral_tsum (fun n => (hm' n).aemeasurable)]
  exact tsum_congr fun n => lintegral_const_mul (poissonPMF r n) (hm n)

theorem shift_sum (u : ℕ → ℝ≥0∞) (hz : u 0 = 0) :
    (∑' k, u k) = ∑' n, u (n+1) := by
  have hs : Summable (fun n : ℕ => u (n+1)) := ENNReal.summable
  have he : (∑' k : ℕ, u k) = u 0 + ∑' n : ℕ, u (n+1) := tsum_eq_zero_add' hs
  exact he.trans ((congrArg (fun x : ℝ≥0∞ => x + ∑' n : ℕ, u (n+1)) hz).trans (zero_add _))

theorem poisson_insert (r : ℝ≥0) (g h : ℕ → ℝ≥0∞) (hz : g 0 = 0)
    (hs : ∀ n, g (n+1) = (↑(n+1) : ℝ≥0∞) * h n) :
    (∫⁻ k, g k ∂poissonMeasure r) = (r : ℝ≥0∞) * ∑' n, poissonPMF r n * h n := by
  refine (poisson_average r g).trans ?_
  have ha : poissonPMF r 0 * g 0 = 0 := by rw [hz,mul_zero]
  refine (shift_sum (fun n => poissonPMF r n * g n) ha).trans ?_
  refine Eq.trans ?_ (ENNReal.tsum_mul_left (a := (r : ℝ≥0∞)) (f := fun n => poissonPMF r n * h n))
  apply tsum_congr
  intro n
  exact (congrArg (fun a => poissonPMF r (n+1) * a) (hs n)).trans
    ((mul_assoc _ _ _).symm.trans ((congrArg (fun a => a * h n) (mass_shift r n)).trans
      (mul_assoc _ _ _)))

theorem mecke_one (r : ℝ≥0) (hF : ∀ n, Measurable (test F n)) :
    (∫⁻ k, ∫⁻ x, sumRemoved F k x ∂iid μ k ∂poissonMeasure r) =
      (r : ℝ≥0∞) * ∫⁻ a, ∫⁻ n, ∫⁻ y, F a (cloud y) ∂iid μ n ∂poissonMeasure r ∂μ := by
  let f := fun (n : ℕ) (a : E) => ∫⁻ y, F a (cloud y) ∂iid μ n
  have hm (n : ℕ) : Measurable (f n) := (hF n).lintegral_prod_right' (ν := iid μ n)
  have hz : (∫⁻ x, sumRemoved F 0 x ∂iid μ 0) = 0 := by simp [sumRemoved]
  exact (poisson_insert r (fun k => ∫⁻ x, sumRemoved F k x ∂iid μ k)
    (fun n => ∫⁻ a, f n a ∂μ) hz (fun n => fixed_count μ F n (hF n))).trans
    (congrArg (fun t => (r : ℝ≥0∞) * t) (poisson_swap μ r f hm).symm)

#print axioms cloud
#print axioms rest
#print axioms cloud_split
#print axioms cloud_card
#print axioms iid
#print axioms remove_preserving
#print axioms remove_integral
#print axioms remove_sum
#print axioms test
#print axioms sumRemoved
#print axioms fixed_count
#print axioms mass_shift
#print axioms poisson_average
#print axioms poisson_swap
#print axioms shift_sum
#print axioms poisson_insert
#print axioms mecke_one
end Paper3.PoissonInsertion
end
