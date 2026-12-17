import Pilot.Paper2Full.PeriodScaleDLR
import Pilot.Paper2Full.PeriodCountingLaw
import Pilot.Paper2Full.PeriodScaledLaw

/-!
# Dilation of actual simple configurations

The image of the underlying point set and the pushforward of the counting
measure agree. This connects the weak-convergence normalization to the
resampling equation on Euclidean configurations.
-/

open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal ContDiff
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2600000
variable {d : ℕ} {a : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem dilated_count_map (ha : a ≠ 0) {X : Set (Space d)} (hx : X.Countable) :
    (Measure.count.restrict X).map (fun y => a • y) =
      Measure.count.restrict ((fun y => a • y) '' X) := by
  let f := fun y : Space d => a • y
  have hm : Measurable f := measurable_const.smul measurable_id
  have hi : Function.Injective f := fun x y h => by
    have h' := congrArg (fun z => a⁻¹ • z) h
    simpa only [f,inv_smul_smul₀ ha] using h'
  ext A hA
  change (Measure.count.restrict X).map f A = Measure.count.restrict (f '' X) A
  rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),Measure.restrict_apply hA,
    inter_comm _ X,inter_comm A,Measure.count_apply (hx.measurableSet.inter (hm hA)),
    Measure.count_apply ((hx.image f).measurableSet.inter hA),← image_inter_preimage,
    hi.encard_image]

theorem config_dilation (ha : a ≠ 0) (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite) :
    (coordinateConfig (dilatedSet a X) (dilated_finite ha X hx)).val =
      (coordinateConfig X hx).val.map (fun y => a • y) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  change Measure.count.restrict (e ⁻¹' dilatedSet a X) =
    (Measure.count.restrict (e ⁻¹' X)).map (fun y => a • y)
  rw [dilated_count_map ha (locally_countable (euclidean_finite X hx))]
  apply congrArg (fun Y : Set (Space d) => Measure.count.restrict Y)
  ext y
  constructor
  · rintro ⟨x,hx',he⟩
    refine ⟨e.symm x,show e (e.symm x) ∈ X by rw [e.apply_symm_apply]; exact hx',?_⟩
    apply e.injective
    rwa [map_smul,e.apply_symm_apply]
  · rintro ⟨x,hx',rfl⟩
    exact ⟨e x,hx',(map_smul e a x).symm⟩

theorem normalized_resampling {P : Measure Ω} (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ uSample, ∀ K : Set (Fin d → ℝ), IsCompact K → (X uSample ∩ K).Finite)
    (ha : 0 < a) {z : ℝ≥0∞} (hz : 0 < z) (hf : z ≠ ∞)
    {v : Space d → ℝ} {M : ℝ}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hb : ∀ x, v x ∈ Icc 0 M)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (h : ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
      Resamples P (fun uSample => (coordinateConfig (X uSample) (hx uSample)).val) t (volume.restrict t) z
        (field (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0))
        (interaction (fun x y => ENNReal.ofReal (v (x-y))) (fun _ _ => 0))) :
    ∃ (z' : ℝ≥0∞) (w : Space d → ℝ), z' = z * ENNReal.ofReal ((a ^ d)⁻¹) ∧
      0 < z' ∧ z' ≠ ∞ ∧ (∀ x, w x = v (a⁻¹ • x)) ∧ ContDiff ℝ ∞ w ∧
      HasCompactSupport w ∧ (∀ x, w x ∈ Icc 0 M) ∧ (∀ x y, ‖x‖ = ‖y‖ → w x = w y) ∧
      ∀ t : Set (Space d), MeasurableSet t → Bornology.IsBounded t →
        Resamples P (fun uSample => (coordinateConfig (dilatedSet a (X uSample))
          (dilated_finite ha.ne' _ (hx uSample))).val) t (volume.restrict t) z'
          (field (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0))
          (interaction (fun x y => ENNReal.ofReal (w (x-y))) (fun _ _ => 0)) := by
  obtain ⟨hp,hf'⟩ := transported_activity ha hz hf d
  obtain ⟨hd,hs,hb',hr',_⟩ := transported_potential ha hv hc hb hr
  refine ⟨_,fun x => v (a⁻¹ • x),rfl,hp,hf',fun _ => rfl,hd,hs,hb',hr',?_⟩
  intro t ht hbt
  have he : (fun u : Ω => (coordinateConfig (dilatedSet a (X u))
      (dilated_finite ha.ne' _ (hx u))).val) =
      fun u => (coordinateConfig (X u) (hx u)).val.map (fun y => a • y) :=
    funext fun u => config_dilation ha.ne' (X u) (hx u)
  rw [he]
  simp only [smul_sub]
  exact transported_all_windows ha h t ht hbt

#print axioms dilated_count_map
#print axioms config_dilation
#print axioms normalized_resampling

end Paper2.Period
