import Pilot.Paper2Full.RadialOriginAverage

/-! Translation error for a uniform origin in a physical box. The bounded
observable is allowed to depend on the size of the box. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1500000
variable {d : ℕ}

theorem cutoff_error (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (v : Space d) {C : ℝ} (F : ℕ → Space d → ℝ) (hf : ∀ M, Measurable (F M))
    (hb : ∀ M y, |F M y| ≤ C) :
    Tendsto (fun M => (∫ y, F M y ∂uniformOrigin A M) -
        (∫ y, (latticeBox A M).indicator (fun x => F M (-v+x)) (v+y) ∂uniformOrigin A M))
        atTop (𝓝 0) := by
  let G (M : ℕ) (y : Space d) := (latticeBox A M).indicator (fun x => F M (-v+x)) (v+y)
  have hg (M : ℕ) : Measurable (G M) :=
    (((hf M).comp (measurable_const.add measurable_id)).indicator (latticeBox_measurable A M)).comp
      (measurable_const.add measurable_id)
  have hgb (M : ℕ) (y : Space d) : |G M y| ≤ C := by
    by_cases h : v+y ∈ latticeBox A M
    · unfold G
      rw [indicator_of_mem h]
      exact hb _ _
    · unfold G
      rw [indicator_of_not_mem h,abs_zero]
      exact (abs_nonneg _).trans (hb M y)
  refine origin_error A ha (isCompact_singleton (x:=v)) F G hf hg hb hgb ?_
  intro M y _ h
  unfold G
  rw [indicator_of_mem (h v (mem_singleton _)),neg_add_cancel_left]

theorem origin_translate (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (v : Space d) {C : ℝ} (F : ℕ → Space d → ℝ) (hf : ∀ M, Measurable (F M))
    (hb : ∀ M y, |F M y| ≤ C) :
    Tendsto (fun M => (∫ y, F M (v+y) ∂uniformOrigin A M) -
        (∫ y, F M y ∂uniformOrigin A M)) atTop (𝓝 0) := by
  have hl := cutoff_error A ha v (fun M y => F M (v+y))
    (fun M => (hf M).comp (measurable_const.add measurable_id)) (fun M y => hb M (v+y))
  have hr := cutoff_error A ha (-v) F hf hb
  have ht := hl.sub hr
  rw [sub_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun M => ?_
  let B := latticeBox A M
  have hB : MeasurableSet B := latticeBox_measurable A M
  have he : (∫ y, B.indicator (F M) (v+y) ∂uniformOrigin A M) =
      ∫ y, B.indicator (fun x => F M (v+x)) (-v+y) ∂uniformOrigin A M := by
    rw [origin_integral,origin_integral]
    apply congrArg (fun r : ℝ => r / (volume B).toReal)
    rw [← integral_indicator hB,← integral_indicator hB]
    let g := B.indicator (fun y => B.indicator (fun x => F M (v+x)) (-v+y))
    refine Eq.trans ?_ (integral_add_left_eq_self g v)
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ B <;> by_cases hv : v+y ∈ B <;> simp [g,hy,hv]
  simp only [add_neg_cancel_left,neg_neg]
  rw [he]
  ring

#print axioms cutoff_error
#print axioms origin_translate
end Paper2.Selection
end
