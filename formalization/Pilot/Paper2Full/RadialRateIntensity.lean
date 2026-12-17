import Pilot.Paper2Full.RadialLocalField
import Pilot.Paper2Full.RadialShiftReference
import Pilot.Paper2Full.BoltzmannCampbell

/-! For a stationary DLR law the intensity equals the expected insertion
rate at the origin. The activity is fixed during the selection of an
ergodic state. The observable is bounded even for unbounded local counts. -/
open Set MeasureTheory Paper2.WindowGNZ Paper2.FiniteGNZ Paper3.PoissonMarked
open scoped ENNReal Classical
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2400000
variable {d : ℕ}

def originRate (z : ℝ≥0∞) (v : Space d → ℝ) (ξ : Measure (Space d)) := z * rateField v ξ 0

theorem originRate_measurable (z : ℝ≥0∞) {v : Space d → ℝ} (hv : Continuous v) :
    Measurable (originRate z v) := measurable_const.mul (window_field_measurable hv 0)

theorem originRate_bound (z : ℝ≥0∞) (v : Space d → ℝ) (ξ : Measure (Space d)) :
    originRate z v ξ ≤ z := by
  have h : rateField v ξ 0 ≤ 1 := by
    simp only [rateField,field,lintegral_zero]
    exact Paper2.Selection.repulsive_factor_le _
  exact (mul_le_mul' (le_refl z) h).trans_eq (mul_one z)

theorem translated_originRate {P : Measure (Measure (Space d))}
    (hp : ∀ w : Space d, P.map (fun ξ => ξ.map (fun y => w+y)) = P)
    (z : ℝ≥0∞) {v : Space d → ℝ} (hv : Continuous v) (a : Space d) :
    (∫⁻ ξ, z * rateField v ξ a ∂P) = ∫⁻ ξ, originRate z v ξ ∂P := by
  let T := fun ξ : Measure (Space d) => ξ.map (fun y => y-a)
  have hm : Measurable T := Measure.measurable_map _ (measurable_id.sub measurable_const)
  have he : P.map T = P := by
    have h : (fun y : Space d => y-a) = (fun y => -a+y) := by funext y; abel
    unfold T
    rw [h,hp]
  calc
    _ = ∫⁻ ξ, originRate z v (T ξ) ∂P := by
      apply lintegral_congr
      intro ξ
      have e := translated_rate hv a a ξ
      rw [sub_self] at e
      exact congrArg (fun u => z*u) e.symm
    _ = ∫⁻ ξ, originRate z v ξ ∂P := by rw [← lintegral_map (originRate_measurable z hv) hm,he]

theorem intensity_from_rate {P : Measure (Measure (Space d))} [IsProbabilityMeasure P]
    (hl : ∀ᵐ ξ ∂P, IsLocallyFiniteMeasure ξ)
    (hp : ∀ w : Space d, P.map (fun ξ => ξ.map (fun y => w+y)) = P)
    {z : ℝ≥0∞} {v : Space d → ℝ} (hv : Continuous v)
    (hr : ∀ a b, ‖a‖ = ‖b‖ → v a = v b)
    (hd : ∀ s : Set (Space d), MeasurableSet s → Bornology.IsBounded s →
      Resamples P id s (volume.restrict s) z (rateField v) (repulsion v))
    {f : Space d → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) :
    (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal (f y) ∂ξ ∂P) =
      (∫⁻ ξ, originRate z v ξ ∂P) * ENNReal.ofReal (∫ y, f y) := by
  let p (x y : Space d) := ENNReal.ofReal (v (x-y))
  let q (_ _ : Space d) : ℝ≥0∞ := 0
  have hm : Measurable (Function.uncurry p) :=
    (hv.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hq : Measurable (Function.uncurry q) := measurable_const
  have hsp (a b : Space d) : p a b = p b a := congrArg ENNReal.ofReal (hr _ _ (norm_sub_rev _ _))
  let s := tsupport f
  have hk : IsCompact s := hs
  have hms := hk.measurableSet
  let G (a : Space d) (_ : Measure (Space d)) := ENNReal.ofReal (f a)
  have hg : Measurable (Function.uncurry G) := hf.measurable.ennreal_ofReal.comp measurable_fst
  have h0 (a) (ha : a ∉ s) (ξ) : G a ξ = 0 := by
    have ha' : f a = 0 := by
      by_contra h
      exact ha (subset_tsupport f (Function.mem_support.mpr h))
    simp [G,ha']
  have hi := boltzmann_campbell (P:=P) (Z:=id) measurable_id hl hms hm hq hsp
    (fun _ _ => rfl) (hd s hms hk.isBounded) (G:=G) hg h0
  refine hi.trans ?_
  have he (a : Space d) : (∫⁻ ξ, z * rateField v ξ a * ENNReal.ofReal (f a) ∂P) =
      (∫⁻ ξ, originRate z v ξ ∂P) * ENNReal.ofReal (f a) := by
    have hmeas : Measurable (fun ξ => z * rateField v ξ a) :=
      measurable_const.mul (window_field_measurable hv a)
    rw [lintegral_mul_const _ hmeas,translated_originRate hp z hv a]
  change (∫⁻ a in s, ∫⁻ ξ, z * rateField v ξ a * ENNReal.ofReal (f a) ∂P) = _
  simp_rw [he]
  rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hs) (ae_of_all _ hn)]
  congr 1
  rw [← lintegral_indicator hms]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s
  · exact indicator_of_mem ha _
  · rw [indicator_of_not_mem ha]
    exact (h0 a ha 0).symm

#print axioms originRate_measurable
#print axioms originRate_bound
#print axioms translated_originRate
#print axioms intensity_from_rate
end Paper2.Selection
end
