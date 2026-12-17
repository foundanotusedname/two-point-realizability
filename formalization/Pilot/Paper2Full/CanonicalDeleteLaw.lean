import Pilot.Paper2Full.CanonicalExample

/-! Paper 2, fixed positive count in a bounded window. The exterior stays
fixed. The law on ordered tuples is normalized at the original count, even
when its compensated Campbell measure is pushed to a smaller stratum. -/
open MeasureTheory Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1300000
variable {E : Type} [MeasurableSpace E] {μ : Measure E} {n : ℕ}
  {u : E → ℝ≥0∞} {K : E → E → ℝ≥0∞}

def countZ (μ : Measure E) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, weight u K x ∂tuples μ n

def countLaw (μ : Measure E) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞) (n : ℕ) :
    Measure (Fin n → E) := (countZ μ u K n)⁻¹ • (tuples μ n).withDensity (weight u K)

def deleteSigma (μ : Measure E) (u : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (η : Measure E) (n : ℕ) : Measure (Measure E) :=
  ((countZ μ u K (n+1))⁻¹ * (↑(n+1) : ℝ≥0∞)) •
    ((tuples μ n).withDensity (weight u K)).map (fill η)

theorem count_probability (h0 : 0 < countZ μ u K n) (ht : countZ μ u K n ≠ ∞) :
    IsProbabilityMeasure (countLaw μ u K n) := by
  constructor
  rw [countLaw,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel h0.ne' ht

theorem free_count_probability (μ : Measure E) [IsFiniteMeasure μ] (hm : 0 < μ Set.univ)
    (n : ℕ) : IsProbabilityMeasure (countLaw μ (fun _ => 1) (fun _ _ => 1) n) :=
  count_probability (free_canonical μ hm n).1 (free_canonical μ hm n).2

theorem count_test (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (ht : countZ μ u K n ≠ ∞) (g : (Fin n → E) → ℝ≥0∞) :
    (∫⁻ x, g x ∂countLaw μ u K n) = (countZ μ u K n)⁻¹ * ∫⁻ x, weight u K x * g x ∂tuples μ n := by
  have hf : ∀ᵐ x ∂tuples μ n, weight u K x < ∞ := ae_lt_top (weight_meas hu hK n) ht
  rw [countLaw,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (weight_meas hu hK n) hf g]
  rfl

theorem deleteSigma_test (hu : Measurable u) (hK : Measurable (Function.uncurry K))
    (η : Measure E) (n : ℕ) {g : Measure E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ξ, g ξ ∂deleteSigma μ u K η n) =
      ((countZ μ u K (n+1))⁻¹ * (↑(n+1) : ℝ≥0∞)) *
        ∫⁻ x, weight u K x * g (fill η x) ∂tuples μ n := by
  rw [deleteSigma,lintegral_smul_measure,smul_eq_mul,lintegral_map hg (fill_meas η n)]
  have hm : Measurable (fun x : Fin n → E => g (fill η x)) := hg.comp (fill_meas η n)
  rw [lintegral_withDensity_eq_lintegral_mul _ (weight_meas hu hK n) hm]
  rfl

/-- C is a compensation on the marked tuple. Agreement on the reference
product suffices, including for tests taking the value infinity. -/
theorem fixed_delete_test [SigmaFinite μ] (η : Measure E)
    (hu : Measurable u) (hK : Measurable (Function.uncurry K)) (hs : ∀ a b, K a b = K b a)
    (h0 : 0 < countZ μ u K (n+1)) (ht : countZ μ u K (n+1) ≠ ∞)
    (C : E → (Fin n → E) → ℝ≥0∞)
    (hi : ∀ᵐ z ∂μ.prod (tuples μ n), insertion u K z.1 z.2 ≠ 0 ∧
      insertion u K z.1 z.2 ≠ ∞ ∧ C z.1 z.2 = (insertion u K z.1 z.2)⁻¹)
    {F : E × Measure E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ∑ i, C (x i) (rest i x) * F (x i,fill η (rest i x)) ∂countLaw μ u K (n+1)) =
      ∫⁻ a, ∫⁻ ξ, F (a,ξ) ∂deleteSigma μ u K η n ∂μ := by
  let G := fun z : E × (Fin n → E) => F (z.1,fill η z.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk ((fill_meas η n).comp measurable_snd))
  have hrest : ∀ᵐ x ∂tuples μ (n+1), ∀ i, C (x i) (rest i x) =
      (insertion u K (x i) (rest i x))⁻¹ := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(remove_preserving μ i).quasiMeasurePreserving.ae hi] with x hx using hx.2.2
  have he : (∫⁻ x, weight u K x * ∑ i, C (x i) (rest i x) * F (x i,fill η (rest i x))
      ∂tuples μ (n+1)) = ∫⁻ x, weight u K x * ∑ i, (insertion u K (x i) (rest i x))⁻¹ *
        G (x i,rest i x) ∂tuples μ (n+1) := by
    apply lintegral_congr_ae
    filter_upwards [hrest] with x hx
    simp only [G,hx]
  have hσ (a : E) : (∫⁻ ξ, F (a,ξ) ∂deleteSigma μ u K η n) =
      ((countZ μ u K (n+1))⁻¹ * (↑(n+1) : ℝ≥0∞)) *
        ∫⁻ y, weight u K y * G (a,y) ∂tuples μ n :=
    deleteSigma_test hu hK η n (g:=fun ξ => F (a,ξ)) (hF.comp (measurable_const.prodMk measurable_id))
  rw [count_test hu hK ht,he,canonical_delete μ hu hK hs hG (hi.mono fun _ h => ⟨h.1,h.2.1⟩)]
  simp_rw [hσ]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h0.ne')
    (ENNReal.natCast_ne_top _)),mul_assoc]

#print axioms count_probability
#print axioms free_count_probability
#print axioms count_test
#print axioms deleteSigma_test
#print axioms fixed_delete_test
end Paper2.Canonical
end
