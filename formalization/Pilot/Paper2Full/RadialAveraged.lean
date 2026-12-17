import Pilot.Paper2Full.RadialView
import Pilot.Paper2Full.RadialStationary
import Mathlib.MeasureTheory.Integral.Prod

/-! The law obtained by observing a random finite configuration from a
uniform origin. Translation invariance holds asymptotically even for
bounded Borel tests and arbitrary size-dependent input laws. -/
open Matrix Set Metric Filter MeasureTheory Paper3.PoissonMarked Paper2.FiniteGNZ
open scoped ENNReal Topology Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 1800000
variable {d : ℕ}

def observedLaw (A : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) (P : Measure (Box (Space d))) :
    Measure (Measure (Space d)) :=
  ((uniformOrigin A M).prod P).map (fun p => fromOrigin p.1 p.2)

theorem observed_probability (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hM : 0 < M) (P : Measure (Box (Space d))) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (observedLaw A M P) := by
  haveI := uniformOrigin_probability A ha hM
  exact isProbabilityMeasure_map fromOrigin_measurable.aemeasurable

theorem observed_integral (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    {M : ℕ} (hM : 0 < M) (P : Measure (Box (Space d))) [IsProbabilityMeasure P]
    {F : Measure (Space d) → ℝ} (hf : Measurable F) {C : ℝ} (hb : ∀ ξ, |F ξ| ≤ C) :
    (∫ ξ, F ξ ∂observedLaw A M P) =
      ∫ y, ∫ x, F (fromOrigin y x) ∂P ∂uniformOrigin A M := by
  haveI := uniformOrigin_probability A ha hM
  rw [observedLaw,integral_map fromOrigin_measurable.aemeasurable hf.aestronglyMeasurable]
  refine integral_prod _ ?_
  exact (integrable_const C).mono' (hf.comp fromOrigin_measurable).aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hb (fromOrigin p.1 p.2)))

theorem observed_stationary (A : Matrix (Fin d) (Fin d) ℝ) (ha : IsUnit A.det)
    (P : ℕ → Measure (Box (Space d))) [∀ M, IsProbabilityMeasure (P M)]
    (v : Space d) {F : Measure (Space d) → ℝ} (hf : Measurable F) {C : ℝ}
    (hb : ∀ ξ, |F ξ| ≤ C) :
    Tendsto (fun M => (∫ ξ, F (ξ.map (fun z => v+z)) ∂observedLaw A M (P M)) -
      (∫ ξ, F ξ ∂observedLaw A M (P M))) atTop (𝓝 0) := by
  let f (M : ℕ) (y : Space d) := ∫ x, F (fromOrigin y x) ∂P M
  have hm : ∀ M, Measurable (f M) := by
    intro M
    exact ((hf.comp fromOrigin_measurable).stronglyMeasurable.integral_prod_right' (ν:=P M)).measurable
  have hbound : ∀ M y, |f M y| ≤ C := by
    intro M y
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ:=P M) (f:=fun x => F (fromOrigin y x))
      (C:=C) (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb (fromOrigin y x)))
    simpa [f,measureReal_def] using h
  have hv : Measurable (fun ξ : Measure (Space d) => F (ξ.map (fun z => v+z))) :=
    hf.comp (Measure.measurable_map _ (measurable_const.add measurable_id))
  apply (origin_translate A ha (-v) f hm hbound).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  rw [observed_integral A ha hM _ hv (fun ξ => hb (ξ.map (fun z => v+z))),observed_integral A ha hM _ hf hb]
  simp only [fromOrigin_shift,f]

#print axioms observed_probability
#print axioms observed_integral
#print axioms observed_stationary
end Paper2.Selection
end
