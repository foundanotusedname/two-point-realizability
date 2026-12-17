import Pilot.Paper2Full.RadialJanossy

/-! The interior weight is obtained by successive insertions, with the
interaction of the added particle with both the exterior and the other
interior particles counted exactly once. -/
open MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2200000
variable {E : Type} [MeasurableSpace E] {n : ℕ}

theorem insert_weight (U : Measure E → E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (hs : ∀ a b, K a b = K b a)
    (hu : ∀ (η : Measure E) (k : ℕ) (x : Fin k → E) a, U (fill η x) a = insertion (U η) K a x)
    (η : Measure E) (x : Fin (n+1) → E) (H : Measure E → ℝ≥0∞) :
    weight (U η) K x * H (fill η x) =
      weight (U η) K (rest 0 x) * (U (fill η (rest 0 x)) (x 0) * H (fill η (rest 0 x) + Measure.dirac (x 0))) := by
  rw [fill_rest,hu,weight_split hs 0 x,mul_assoc]

theorem integrate_inserted_weight (μ : Measure E) [SigmaFinite μ]
    (U : Measure E → E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (hm : Measurable (Function.uncurry U)) (hk : Measurable (Function.uncurry K))
    (hs : ∀ a b, K a b = K b a)
    (hu : ∀ (η : Measure E) (k : ℕ) (x : Fin k → E) a, U (fill η x) a = insertion (U η) K a x)
    (η : Measure E) {H : Measure E → ℝ≥0∞} (hh : Measurable H) (n : ℕ) :
    (∫⁻ x, weight (U η) K x * H (fill η x) ∂tuples μ (n+1)) =
      ∫⁻ a, ∫⁻ y, weight (U η) K y * (U (fill η y) a * H (fill η y + Measure.dirac a))
        ∂tuples μ n ∂μ := by
  let F (p : E × (Fin n → E)) := weight (U η) K p.2 *
    (U (fill η p.2) p.1 * H (fill η p.2 + Measure.dirac p.1))
  have hη : Measurable (U η) := hm.comp (measurable_const.prodMk measurable_id)
  have hy : Measurable (fun p : E × (Fin n → E) => fill η p.2) := (fill_meas η n).comp measurable_snd
  have hf : Measurable F := ((weight_meas hη hk n).comp measurable_snd).mul
    ((hm.comp (hy.prodMk measurable_fst)).mul (hh.comp (hy.add (Measure.measurable_dirac.comp measurable_fst))))
  refine Eq.trans ?_ (((remove_preserving μ (0 : Fin (n+1))).lintegral_comp hf).trans
    (lintegral_prod F hf.aemeasurable))
  exact lintegral_congr fun x => insert_weight U K hs hu η x H

#print axioms insert_weight
#print axioms integrate_inserted_weight
end Paper2.Selection
end
