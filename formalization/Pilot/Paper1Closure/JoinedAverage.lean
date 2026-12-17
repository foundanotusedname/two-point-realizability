import Pilot.Paper1Closure.JoinedInput

/-! Exact disintegration into the four independent input fields.  Keeping the
constant inside the outer integral lets the same identity handle a mean and
a covariance, without assuming integrability of a candidate covariance row. -/
open MeasureTheory Paper1Full.Resampling Paper1.Boxes Paper1.Boxes.Greedy
noncomputable section
namespace Paper1.Closure.JoinedInput
variable {d : ℕ}
local instance (N : ℕ) : MeasurableSpace (Finset (Fin N)) := AllMarks.valueSpace N
local instance : IsProbabilityMeasure Paper1Phase.FluxReal.uniform := Paper1Phase.FluxReal.uniform_prob

theorem subtract_const {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hi : Integrable f μ) (c : ℝ) :
    (∫ x, f x ∂μ) - c = ∫ x, f x - c ∂μ := by
  rw [integral_sub hi (integrable_const _)]
  simp

theorem layers_sub {I A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : (I → A × B) → ℝ) (hm : Measurable F) (hi : Integrable F (iid (μ.prod ν) I)) (c : ℝ) :
    (∫ z, F z ∂iid (μ.prod ν) I) - c =
      ∫ x, ((∫ y, F (Layers.join (x,y)) ∂iid ν I) - c) ∂iid μ I := by
  have h := ((Layers.join_law μ ν I).integrable_comp hm.aestronglyMeasurable).mpr hi
  rw [Layers.integrate μ ν F hm hi]
  exact subtract_const h.integral_prod_left c

def combine (w : Tape d) (a : Grid d → Bool) (U : Grid d → ℝ) (m : Grid d → AllMarks.Label) :=
  Layers.join (Layers.join (w,Layers.join (a,U)),m)

theorem unpack (F : (Grid d → Label) → ℝ) (hm : Measurable F) (hb : ∀ z, |F z| ≤ 1) (c : ℝ) :
    (∫ z, F z ∂iid law (Grid d)) - c =
    ∫ w, ∫ a, ((∫ U, ∫ m, F (combine w a U m) ∂iid AllMarks.source (Grid d)
      ∂iid Paper1Phase.FluxReal.uniform (Grid d)) - c) ∂Arrow.law d ∂tapeLaw d := by
  have hi : Integrable F (iid law (Grid d)) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hb z))
  let G := fun z : Grid d → Base => ∫ m, F (Layers.join (z,m)) ∂iid AllMarks.source (Grid d)
  have hg : Measurable G := (hm.comp Layers.join_meas).stronglyMeasurable.integral_prod_right'.measurable
  have hgi : Integrable G (iid baseLaw (Grid d)) :=
    (((Layers.join_law baseLaw AllMarks.source (Grid d)).integrable_comp
      hm.aestronglyMeasurable).mpr hi).integral_prod_left
  rw [marks_average F hm hi]
  refine (layers_sub (iid Greedy.fair ℕ) FlowInput.site G hg hgi c).trans ?_
  apply integral_congr_ae
  have hG := ((Layers.join_law (iid Greedy.fair ℕ) FlowInput.site (Grid d)).integrable_comp
    hg.aestronglyMeasurable).mpr hgi
  filter_upwards [hG.prod_right_ae] with w hw
  exact layers_sub Greedy.fair Paper1Phase.FluxReal.uniform (fun p => G (Layers.join (w,p)))
    (hg.comp (Layers.join_meas.comp (measurable_const.prodMk measurable_id))) hw c

#print axioms subtract_const
#print axioms layers_sub
#print axioms combine
#print axioms unpack
end Paper1.Closure.JoinedInput
end
