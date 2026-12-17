import Pilot.Paper2Full.CanonicalConcentration
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! Spatial averaging against an arbitrary finite-volume window. Translating
an integrable kernel gives a bounded weight on the configuration space. -/
open MeasureTheory Set Paper3.PoissonMarked Paper2.PairProcess Paper2.Rare
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
set_option maxHeartbeats 1600000
variable {d : ℕ} {f : Space d → ℝ} {s : Set (Space d)}

def spatialWeight (s : Set (Space d)) (f : Space d → ℝ) (y : Space d) := ∫ x in s, f (x-y)

theorem spatial_translate (hi : Integrable f) (y : Space d) :
    Integrable (fun x => f (x-y)) :=
  ((measurePreserving_sub_right volume y).integrable_comp hi.aestronglyMeasurable).mpr hi

theorem spatial_le (hi : Integrable f) (h0 : ∀ x, 0 ≤ f x) (s : Set (Space d)) (y : Space d) :
    spatialWeight s f y ≤ ∫ u, f u := by
  unfold spatialWeight
  exact (setIntegral_le_integral (spatial_translate hi y)
    (ae_of_all _ fun x => h0 (x-y))).trans_eq (integral_sub_right_eq_self f y)

theorem spatial_weight_data (hf : Measurable f) (hi : Integrable f) (ht : volume s ≠ ∞) :
    Measurable (spatialWeight s f) ∧ Integrable (spatialWeight s f) ∧
    (∫ y, spatialWeight s f y) = (volume s).toReal * ∫ u, f u := by
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using ht.lt_top⟩
  have hm : Measurable (Function.uncurry (fun x y => f (x-y))) :=
    hf.comp (measurable_fst.sub measurable_snd)
  have hj : Integrable (Function.uncurry (fun x y => f (x-y))) ((volume.restrict s).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => hi.comp_sub_left x,?_⟩
    change Integrable (fun x => ∫ y, ‖f (x-y)‖) (volume.restrict s)
    simp_rw [integral_sub_left_eq_self (fun u => ‖f u‖) volume]
    exact integrable_const _
  refine ⟨(hm.stronglyMeasurable.integral_prod_left (μ:=volume.restrict s)).measurable,
    hj.integral_prod_right,?_⟩
  unfold spatialWeight
  rw [← integral_integral_swap hj]
  simp_rw [integral_sub_left_eq_self f volume]
  rw [setIntegral_const,smul_eq_mul]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Measure (Space d)}
  {ρ : ℝ} {g : Space d → ℝ}

theorem spatial_fubini (h : IsPair P Z ρ g) (hf : Measurable f) (hi : Integrable f)
    (h0 : ∀ x, 0 ≤ f x) (ht : volume s ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (Function.uncurry (fun x y => f (x-y)))
      ((volume.restrict s).prod (Z ω)) ∧
      (∫ x in s, ∫ y, f (x-y) ∂Z ω) = ∫ y, spatialWeight s f y ∂Z ω := by
  obtain ⟨hm,hw,_⟩ := spatial_weight_data hf hi ht
  have hp : ∀ y, 0 ≤ spatialWeight s f y := fun y => integral_nonneg (fun x => h0 (x-y))
  have ha : ∀ᵐ ω ∂P, (∫⁻ y, ENNReal.ofReal (spatialWeight s f y) ∂Z ω) < ∞ := by
    apply ae_lt_top ((Measure.measurable_lintegral hm.ennreal_ofReal).comp h.measurable)
    change (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (spatialWeight s f y) ∂Z ω ∂P) ≠ ∞
    rw [first_test h.measurable h.first hm.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hp)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  filter_upwards [h.locallyFinite,ha] with ω hω hfin
  haveI : IsLocallyFiniteMeasure (Z ω) := hω
  have hy : Integrable (spatialWeight s f) (Z ω) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr hfin⟩
  have hm' : Measurable (Function.uncurry (fun x y => f (x-y))) :=
    hf.comp (measurable_fst.sub measurable_snd)
  have hj : Integrable (Function.uncurry (fun x y => f (x-y))) ((volume.restrict s).prod (Z ω)) := by
    apply (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => (spatial_translate hi y).integrableOn,?_⟩
    change Integrable (fun y => ∫ x in s, ‖f (x-y)‖) (Z ω)
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (h0 _)]
    exact hy
  exact ⟨hj,integral_integral_swap hj⟩

#print axioms spatial_translate
#print axioms spatial_le
#print axioms spatial_weight_data
#print axioms spatial_fubini
end Paper2.Canonical
end
