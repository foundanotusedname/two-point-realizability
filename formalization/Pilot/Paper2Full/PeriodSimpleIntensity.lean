import Pilot.Paper2Full.PeriodSimpleSpace
import Pilot.Paper2Full.PeriodUnitTest

/-! From the insertion rate to the first moment on all signed coordinate tests. -/
open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3400000
variable {d : ℕ} {P : Measure (Measure (Space d))}
  {B : Measure (SimpleSpace d)}

theorem euclidean_test_pullback {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) :
    Continuous (f ∘ EuclideanSpace.equiv (Fin d) ℝ) ∧
    HasCompactSupport (f ∘ EuclideanSpace.equiv (Fin d) ℝ) ∧
    (∫ x : Space d, f ((EuclideanSpace.equiv (Fin d) ℝ) x)) = ∫ y, f y := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_equiv (Fin d)
  refine ⟨hf.comp e.continuous,?_,?_⟩
  · have hK : IsCompact (e.symm '' tsupport f) := hs.image e.symm.continuous
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro x hx
    exact ⟨e x,subset_tsupport f (show e x ∈ Function.support f from hx),e.symm_apply_apply x⟩
  · exact (integral_map he.measurable.aemeasurable hf.measurable.aestronglyMeasurable).symm.trans
      (by rw [he.map_eq])

theorem simpleRead_integral (u : SimpleSpace d) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) :
    observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u) =
      ∫ x, f ((EuclideanSpace.equiv (Fin d) ℝ) x) ∂u.val := by
  obtain ⟨hc,hk,_⟩ := euclidean_test_pullback hf hs
  have h := coordinate_integral (simpleRead u) (simpleRead_finite u) hc hk
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,localIntegral,simpleRead_val] at h
  exact h.symm

theorem simpleRead_nonneg_mean (hb : B.map Subtype.val = P) {R : ℝ≥0∞} (hr : R ≠ ∞)
    (hmean : ∀ g : Space d → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) →
      (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (g y) ∂ξ ∂P) = R * ENNReal.ofReal (∫ y, g y))
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
    Integrable (fun u => observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u)) B ∧
    (∫ u, observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u) ∂B) =
      R.toReal * ∫ y, f y := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let g := f ∘ e
  obtain ⟨hc,hk,hi⟩ := euclidean_test_pullback hf hs
  have hg : ∀ y, 0 ≤ g y := fun y => hn (e y)
  let F (ξ : Measure (Space d)) := ∫⁻ y, ENNReal.ofReal (g y) ∂ξ
  have hm : Measurable F := Measure.measurable_lintegral hc.measurable.ennreal_ofReal
  have hu : Measurable (fun u : SimpleSpace d => F u.val) := hm.comp measurable_subtype_coe
  have he : (fun u => observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u)) =
      fun u => (F u.val).toReal := by
    funext u
    rw [simpleRead_integral u hf hs]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg) hc.measurable.aestronglyMeasurable
  have ht (u : SimpleSpace d) : F u.val < ∞ := by
    haveI := u.property.1
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hk) (ae_of_all _ hg)]
    exact ENNReal.ofReal_lt_top
  have htot : (∫⁻ u, F u.val ∂B) = R * ENNReal.ofReal (∫ y, f y) := by
    rw [← lintegral_map hm measurable_subtype_coe,hb]
    have ht' := hmean g hc hk hg
    have he' : (∫ y, g y) = ∫ y, f y := hi
    rw [he'] at ht'
    exact ht'
  rw [he]
  constructor
  · apply integrable_toReal_of_lintegral_ne_top hu.aemeasurable
    rw [htot]
    exact ENNReal.mul_ne_top hr ENNReal.ofReal_ne_top
  · rw [integral_toReal hu.aemeasurable (ae_of_all _ ht),htot,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (integral_nonneg hn)]

theorem simpleRead_signed_mean (hb : B.map Subtype.val = P) {R : ℝ≥0∞} (hr : R ≠ ∞)
    (hmean : ∀ g : Space d → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) →
      (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (g y) ∂ξ ∂P) = R * ENNReal.ofReal (∫ y, g y))
    (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ u, observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (simpleRead u) ∂B) =
      R.toReal * ∫ y, f y := by
  let g := fun y => |f y| + f y
  let h := fun y => |f y|
  have hc : Continuous g := hf.abs.add hf
  have hd : Continuous h := hf.abs
  have hg : HasCompactSupport g := hs.abs.add hs
  have hh : HasCompactSupport h := hs.abs
  have he : f = fun y => g y - h y := by funext y; simp [g,h]
  obtain ⟨ig,eg⟩ := simpleRead_nonneg_mean hb hr hmean hc hg
    (fun y => by dsimp [g]; linarith [neg_le_abs (f y)])
  obtain ⟨ih,eh⟩ := simpleRead_nonneg_mean hb hr hmean hd hh (fun y => abs_nonneg _)
  let O (k : (Fin d → ℝ) → ℝ) (u : SimpleSpace d) :=
    observable (fun y : Fin 1 → Fin d → ℝ => k (y 0)) (simpleRead u)
  have ho : O f = fun u => O g u - O h u := by
    funext u
    haveI := u.property.1
    obtain ⟨cg,sg,_⟩ := euclidean_test_pullback hc hg
    obtain ⟨ch,sh,_⟩ := euclidean_test_pullback hd hh
    unfold O
    rw [simpleRead_integral u hf hs,simpleRead_integral u hc hg,simpleRead_integral u hd hh]
    change _ = (∫ x, (g ∘ EuclideanSpace.equiv (Fin d) ℝ) x ∂u.val) -
      ∫ x, (h ∘ EuclideanSpace.equiv (Fin d) ℝ) x ∂u.val
    rw [← integral_sub (cg.integrable_of_hasCompactSupport sg) (ch.integrable_of_hasCompactSupport sh)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrFun he _
  change (∫ u, O f u ∂B) = _
  rw [ho]
  unfold O
  rw [integral_sub ig ih,eg,eh,← mul_sub,← integral_sub (hc.integrable_of_hasCompactSupport hg)
    (hd.integrable_of_hasCompactSupport hh)]
  exact congrArg (fun t : (Fin d → ℝ) → ℝ => R.toReal * ∫ y, t y ∂volume) he.symm

theorem rate_lower_from_unit {R : ℝ≥0∞} {r : ℝ}
    (hmean : ∀ g : Space d → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) →
      (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (g y) ∂ξ ∂P) = R * ENNReal.ofReal (∫ y, g y))
    (hl : ∀ g : Space d → ℝ, Continuous g → HasCompactSupport g → (∀ y, 0 ≤ g y) →
      (∫ y, g y) = 1 → ENNReal.ofReal r ≤ ∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (g y) ∂ξ ∂P)
    (hr : R ≠ ∞) : r ≤ R.toReal := by
  obtain ⟨f,hf,hs,hn,hu⟩ := exists_unit_test (Fin d)
  obtain ⟨hc,hk,hi⟩ := euclidean_test_pullback hf hs
  have h := hl _ hc hk (fun y => hn _) (hi.trans hu)
  have he : (∫ x, (f ∘ EuclideanSpace.equiv (Fin d) ℝ) x) = 1 := hi.trans hu
  rw [hmean _ hc hk (fun y => hn _),he,ENNReal.ofReal_one,mul_one] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hr).mp h

#print axioms euclidean_test_pullback
#print axioms simpleRead_integral
#print axioms simpleRead_nonneg_mean
#print axioms simpleRead_signed_mean
#print axioms rate_lower_from_unit
end Paper2.Period
