import Pilot.Paper2Full.RadialJanossyIntegrals
import Pilot.Paper2Full.CanMeasWeight

/-! Exact Janossy densities from insertion, before normalization by the
exterior marginal. The reference law in each term is the original law
restricted to the event that the window is empty. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 3200000
variable {E : Type} [MeasurableSpace E]

def weightedTest (μ : Measure E) [SigmaFinite μ] (U : Measure E → E → ℝ≥0∞)
    (K : E → E → ℝ≥0∞) (n : ℕ) (H : Measure E → ℝ≥0∞) (η : Measure E) :=
  ∫⁻ x, weight (U η) K x * H (fill η x) ∂tuples μ n

theorem weightedTest_meas (μ : Measure E) [SigmaFinite μ]
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    (n : ℕ) {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    Measurable (weightedTest μ U K n H) :=
  ((Canonical.weight_family_meas hm hk n).mul
    (hh.comp (Canonical.fill_family_meas n))).lintegral_prod_right' (ν:=tuples μ n)

theorem weightedTest_step (μ : Measure E) [SigmaFinite μ]
    (Q : Measure (Measure E)) [SFinite Q]
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    (hsym : ∀ a b, K a b = K b a)
    (hu : ∀ (η : Measure E) (k : ℕ) (x : Fin k → E) a, U (fill η x) a = insertion (U η) K a x)
    {z : ℝ≥0∞} (hz : z ≠ ∞) (n : ℕ) {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ a, ∫⁻ η, weightedTest μ U K n (fun ξ => z * U ξ a * H (ξ + Measure.dirac a)) η ∂Q ∂μ) =
      z * ∫⁻ η, weightedTest μ U K (n+1) H η ∂Q := by
  let F (p : E × Measure E) := weightedTest μ U K n
    (fun ξ => z * U ξ p.1 * H (ξ + Measure.dirac p.1)) p.2
  have hF : Measurable F := by
    have hv : Measurable (fun p : (E × Measure E) × (Fin n → E) => (p.1.2,p.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hy := (Canonical.fill_family_meas n).comp hv
    have ha : Measurable (fun p : (E × Measure E) × (Fin n → E) => p.1.1) :=
      measurable_fst.comp measurable_fst
    exact (((Canonical.weight_family_meas hm hk n).comp hv).mul
      ((measurable_const.mul (hm.comp (hy.prodMk ha))).mul
        (hh.comp (hy.add (Measure.measurable_dirac.comp ha))))).lintegral_prod_right' (ν:=tuples μ n)
  change (∫⁻ a, ∫⁻ η, F (a,η) ∂Q ∂μ) = _
  rw [lintegral_lintegral_swap (f:=fun a η => F (a,η)) hF.aemeasurable,
    ← lintegral_const_mul' _ _ hz]
  apply lintegral_congr
  intro η
  unfold F weightedTest
  rw [integrate_inserted_weight μ U K hm hk hsym hu η hh n,← lintegral_const_mul' _ _ hz]
  apply lintegral_congr
  intro a
  rw [← lintegral_const_mul' _ _ hz]
  apply lintegral_congr
  intro y
  change weight (U η) K y * (z * U (fill η y) a * H (fill η y + Measure.dirac a)) =
    z * (weight (U η) K y * (U (fill η y) a * H (fill η y + Measure.dirac a)))
  ac_rfl

theorem sector_expansion (P : Measure (Measure E)) [IsFiniteMeasure P]
    {s : Set E} (hs : MeasurableSet s) (μ : Measure E) [SigmaFinite μ]
    {U : Measure E → E → ℝ≥0∞} {K : E → E → ℝ≥0∞}
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    (hsym : ∀ a b, K a b = K b a)
    (hu : ∀ (η : Measure E) (k : ℕ) (x : Fin k → E) a, U (fill η x) a = insertion (U η) K a x)
    {z : ℝ≥0∞} (hz : z ≠ ∞)
    (h : ∀ G : Measure E → ℝ≥0∞, Measurable G →
      (∫⁻ ξ, ξ s * G ξ ∂P) = ∫⁻ a in s, ∫⁻ ξ, z * U ξ a * G (ξ + Measure.dirac a) ∂P ∂μ)
    (n : ℕ) {H : Measure E → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ ξ, sector s n H ξ ∂P) = coeff z n * ∫⁻ ξ in {η : Measure E | η s = 0},
      weightedTest (μ.restrict s) U K n H ξ ∂P := by
  induction n generalizing H with
  | zero =>
    have he : MeasurableSet {η : Measure E | η s = 0} :=
      (Measure.measurable_coe hs) (measurableSet_singleton 0)
    rw [← lintegral_indicator he,show coeff z 0 = 1 by simp [coeff],one_mul]
    apply lintegral_congr
    intro ξ
    by_cases hξ : ξ s = 0
    · rw [indicator_of_mem (show ξ ∈ {η : Measure E | η s = 0} from hξ)]
      simp [sector,hξ,weightedTest,weight,pairs,fill,tuples,Measure.pi_univ]
    · rw [indicator_of_not_mem (show ξ ∉ {η : Measure E | η s = 0} from hξ)]
      simp [sector,hξ]
  | succ n ih =>
    have ht : coeff z n ≠ ∞ := by
      rw [coeff,div_eq_mul_inv]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hz) (ENNReal.inv_ne_top.mpr (by positivity))
    have ha (a : E) : Measurable (fun ξ => z * U ξ a * H (ξ + Measure.dirac a)) :=
      (measurable_const.mul (hm.comp (measurable_id.prodMk measurable_const))).mul
        (hh.comp (measurable_id.add measurable_const))
    have he := (janossy_step P hs μ z U h n hh).trans
      (lintegral_congr (μ:=μ.restrict s) fun a => ih (ha a))
    rw [lintegral_const_mul' _ _ ht,weightedTest_step _ _ hm hk hsym hu hz n hh,
      ← mul_assoc,← coeff_succ,Nat.cast_succ,mul_comm (coeff z (n+1)),mul_assoc] at he
    have hne : (n:ℝ≥0∞)+1 ≠ 0 := (zero_lt_one.trans_le (le_add_left le_rfl)).ne'
    have hfin : (n:ℝ≥0∞)+1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
    have h' := congrArg (fun a : ℝ≥0∞ => ((n:ℝ≥0∞)+1)⁻¹ * a) he
    simpa only [← mul_assoc,ENNReal.inv_mul_cancel hne hfin,one_mul] using h'

#print axioms weightedTest_meas
#print axioms weightedTest_step
#print axioms sector_expansion
end Paper2.Selection
end
