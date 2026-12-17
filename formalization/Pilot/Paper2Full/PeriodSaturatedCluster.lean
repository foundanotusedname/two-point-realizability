import Pilot.Paper2Full.PeriodWeakCluster
import Pilot.Paper2Full.PeriodSaturatedLimit

/-!
# Integrability at a saturated cluster point

Saturation controls the limiting tests even when only the approximating
laws are supplied with fourth-moment bounds. Coordinate counting measures
are mapped back to the Euclidean space before testing weak convergence.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Saturation
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3400000
variable {Ω : Type} {d : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]

theorem map_coordinate_config (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite) :
    (Measure.count.restrict X).map (EuclideanSpace.equiv (Fin d) ℝ).symm =
      (coordinateConfig X hx).val := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have he : e ⁻¹' X = e.symm '' X := by
    ext x
    constructor
    · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      exact show e (e.symm y) ∈ X by rw [e.apply_symm_apply]; exact hy
  have hm := e.symm.continuous.measurable
  have hc := locally_countable hx
  change (Measure.count.restrict X).map e.symm = Measure.count.restrict (e ⁻¹' X)
  rw [he]
  ext A hA
  rw [Measure.map_apply hm hA,Measure.restrict_apply (hm hA),Measure.restrict_apply hA,
    inter_comm _ X,inter_comm A,Measure.count_apply (hc.measurableSet.inter (hm hA)),
    Measure.count_apply ((hc.image e.symm).measurableSet.inter hA),← image_inter_preimage,
    e.symm.injective.encard_image]

theorem coordinate_config_measurable_val (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hZ : Measurable (fun z => Measure.count.restrict (X z))) :
    Measurable (fun z => (coordinateConfig (X z) (hx z)).val) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have he : (fun z => (coordinateConfig (X z) (hx z)).val) =
      fun z => (Measure.count.restrict (X z)).map e.symm :=
    funext fun z => (map_coordinate_config (X z) (hx z)).symm
  rw [he]
  exact (Measure.measurable_map _ e.symm.continuous.measurable).comp hZ

theorem saturated_cluster_moments [Nonempty (Fin d)] {m : ℕ} [Nonempty (Fin m)]
    {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ} (hv : generic V) [IsProbabilityMeasure μ]
    (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (hZ : Measurable (fun z => Measure.count.restrict (X z)))
    (hp : ∀ v : Fin d → ℝ, μ.map (fun z => (Measure.count.restrict (X z)).map (v + ·)) =
      μ.map (fun z => Measure.count.restrict (X z)))
    (hsupp : ∀ᵐ z ∂μ, supported V (X z))
    (he : intensity μ (fun z => Measure.count.restrict (X z)) = density V)
    (hY : ∀ n, Measurable (fun z => (coordinateConfig (Y n z) (hy n z)).val))
    (h4 : ∀ C : Set (Space d), IsCompact C → ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ C)^4 ∂(P n).map (fun z => (coordinateConfig (Y n z) (hy n z)).val)) ≤ B)
    (hj1 : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (P n))
    (hj2 : ∀ n, ∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (P n))
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂(P n).map (fun z => (coordinateConfig (Y n z) (hy n z)).val))
        atTop (𝓝 (∫ ξ, F ξ ∂μ.map (fun z => (coordinateConfig (X z) (hx z)).val)))) :
    (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop (𝓝 (∫ z, observable f (X z) ∂μ))) ∧
    (∀ f : (Fin 2 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ z, observable f (Y n z) ∂P n) atTop (𝓝 (∫ z, observable f (X z) ∂μ))) ∧
    (∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun n => ∫ z, Real.exp (-observable f (Y n z)) ∂P n) atTop
        (𝓝 (∫ z, Real.exp (-observable f (X z)) ∂μ))) := by
  have hX := coordinate_config_measurable_val X hx hZ
  exact weak_cluster_moments P X Y hx hy hX hY h4
    (fun _ hf hs => (saturated_test_interval hv hZ hp hsupp he hf hs continuous_id).1)
    (fun _ hf hs => (saturated_test_interval hv hZ hp hsupp he hf hs continuous_id).1)
    hj1 hj2 hw

#print axioms map_coordinate_config
#print axioms coordinate_config_measurable_val
#print axioms saturated_cluster_moments
end Paper2.Period
