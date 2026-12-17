import Pilot.Paper2Full.PeriodSaturatedCluster
import Pilot.Paper2Full.PeriodActualTests
import Pilot.Paper2Full.PeriodPackingTests
import Pilot.Paper2Full.PeriodUnitTest

/-!
# Intensity identification before saturation

Packing gives integrability under the supported limit law. A unit-integral
one-point test identifies the intensity from first moment convergence,
without assuming the limit attains the packing density.
-/
open Set MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked Paper2.Saturation
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 3600000
variable {Ω : Type} {d m : ℕ} [Nonempty (Fin d)] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

theorem supported_one_integrable (hv : generic V) (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hZ : Measurable (fun z => Measure.count.restrict (X z)))
    (hsupp : ∀ᵐ z ∂μ, supported V (X z))
    {f : (Fin 1 → Fin d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun z => observable f (X z)) μ := by
  have hm := (measurable_from_counts X hx (coordinate_config_measurable_val X hx hZ)).1 f hf hs
  obtain ⟨_,M,_,_,_,hb⟩ := supported_observation hv hf hs (G := id) continuous_id
  apply (integrable_const M).mono' hm.aestronglyMeasurable
  filter_upwards [hsupp] with z hz
  rw [Real.norm_eq_abs]
  exact hb (X z) hz

theorem supported_unit_intensity (hv : generic V) (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hZ : Measurable (fun z => Measure.count.restrict (X z)))
    (hp : ∀ v : Fin d → ℝ, μ.map (fun z => (Measure.count.restrict (X z)).map (v + ·)) =
      μ.map (fun z => Measure.count.restrict (X z)))
    (hsupp : ∀ᵐ z ∂μ, supported V (X z))
    {f : (Fin d → ℝ) → ℝ} (hc : Continuous f) (hk : HasCompactSupport f)
    (hn : ∀ y, 0 ≤ f y) (hu : (∫ y, f y ∂volume) = 1) :
    (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (X z) ∂μ) =
      intensity μ (fun z => Measure.count.restrict (X z)) := by
  let Z (z : Ω) := Measure.count.restrict (X z)
  have hfirst := stationary_first hv hZ hp (show ∀ᵐ z ∂μ, ∃ S, Z z = Measure.count.restrict S ∧
      supported V S from hsupp.mono fun z hz => ⟨X z,rfl,hz⟩)
  haveI hloc (z : Ω) : IsLocallyFiniteMeasure (Z z) := by
    constructor
    intro a
    refine ⟨Metric.closedBall a 1,Metric.closedBall_mem_nhds a zero_lt_one,?_⟩
    rw [show Z z = Measure.count.restrict (X z) from rfl,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,inter_comm]
    exact Measure.count_apply_lt_top.mpr (hx z _ (isCompact_closedBall a _))
  let g (z : Ω) := ∫⁻ x, ENNReal.ofReal (f x) ∂Z z
  have hgm : Measurable g := (Measure.measurable_lintegral hc.measurable.ennreal_ofReal).comp hZ
  have hgi (z : Ω) : Integrable f (Z z) := hc.integrable_of_hasCompactSupport hk
  have hg (z : Ω) : g z < ∞ := by
    change (∫⁻ x, ENNReal.ofReal (f x) ∂Z z) < ∞
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi z) (ae_of_all _ hn)]
    exact ENNReal.ofReal_lt_top
  have he (z : Ω) : observable (fun y : Fin 1 → Fin d → ℝ => f (y 0)) (X z) = (g z).toReal := by
    unfold g
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all (Z z) hn) hc.measurable.aestronglyMeasurable]
    change _ = ∫ x in X z, f x ∂Measure.count
    rw [observable_one,integral_countable f (locally_countable (hx z)) (hgi z)]
    simp only [count_real_singleton,one_smul]
  have hi : 0 ≤ intensity μ Z := measureReal_nonneg
  calc
    _ = ∫ z, (g z).toReal ∂μ := integral_congr_ae (ae_of_all _ he)
    _ = ∫ x, f x ∂μ.bind Z := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all (μ.bind Z) hn) hc.measurable.aestronglyMeasurable,
        Measure.lintegral_bind hZ.aemeasurable hc.measurable.ennreal_ofReal.aemeasurable,
        integral_toReal hgm.aemeasurable (ae_of_all _ hg)]
    _ = intensity μ Z := by
      change μ.bind Z = ENNReal.ofReal (intensity μ Z) • volume at hfirst
      rw [hfirst,integral_smul_measure,ENNReal.toReal_ofReal hi,smul_eq_mul,hu,mul_one]

theorem identify_cluster_intensity [Nonempty (Fin m)] {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] (hv : generic V)
    (P : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : Ω → Set (Fin d → ℝ)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hx : ∀ z, ∀ K : Set (Fin d → ℝ), IsCompact K → (X z ∩ K).Finite)
    (hy : ∀ n z, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n z ∩ K).Finite)
    (hZ : Measurable (fun z => Measure.count.restrict (X z)))
    (hp : ∀ v : Fin d → ℝ, μ.map (fun z => (Measure.count.restrict (X z)).map (v + ·)) =
      μ.map (fun z => Measure.count.restrict (X z)))
    (hsupp : ∀ᵐ z ∂μ, supported V (X z))
    (hY : ∀ n, Measurable (fun z => (coordinateConfig (Y n z) (hy n z)).val))
    (h4 : ∀ C : Set (Space d), IsCompact C → ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ C)^4 ∂(P n).map (fun z => (coordinateConfig (Y n z) (hy n z)).val)) ≤ B)
    (hj1 : ∀ n, ∀ f : (Fin 1 → Fin d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun z => observable f (Y n z)) (P n))
    {R : ℕ → ℝ} (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, density V - ε ≤ R n)
    (hmean : ∀ n, ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      (∫ z, observable (fun y : Fin 1 → Fin d → ℝ => g (y 0)) (Y n z) ∂P n) =
        R n * ∫ y, g y ∂volume)
    (hw : ∀ F : Measure (Space d) → ℝ, Measurable F →
      Continuous (fun ξ : LocalConfig d => F ξ.val) → (∃ B, ∀ ξ, |F ξ| ≤ B) →
      Tendsto (fun n => ∫ ξ, F ξ ∂(P n).map (fun z => (coordinateConfig (Y n z) (hy n z)).val))
        atTop (𝓝 (∫ ξ, F ξ ∂μ.map (fun z => (coordinateConfig (X z) (hx z)).val)))) :
    intensity μ (fun z => Measure.count.restrict (X z)) = density V ∧
      Tendsto R atTop (𝓝 (density V)) := by
  letI : MeasurableSpace (LocalConfig d) := borel _
  letI : BorelSpace (LocalConfig d) := ⟨rfl⟩
  obtain ⟨φ,hφ,sφ,nφ,uφ⟩ := exists_unit_test (Fin d)
  let f (y : Fin 1 → Fin d → ℝ) := φ (y 0)
  have hf : Continuous f := hφ.comp (continuous_apply 0)
  have sf : HasCompactSupport f := one_support sφ
  have hi := supported_one_integrable hv X hx hZ hsupp hf sf
  have hX := coordinate_config_measurable_val X hx hZ
  have ht := transfer_observation_law (μ := μ) P (fun z => coordinateConfig (X z) (hx z))
    (fun n z => coordinateConfig (Y n z) (hy n z)) hX hY hw
  have hlim := first_expectation_limit P X Y hx hy (coordinate_fourth P Y hy hY h4)
    hf sf hi (fun n => hj1 n f hf sf) ht
  have he (n : ℕ) : (∫ z, observable f (Y n z) ∂P n) = R n := by
    simpa only [uφ,mul_one] using hmean n φ hφ sφ
  have he' : (∫ z, observable f (X z) ∂μ) = intensity μ (fun z => Measure.count.restrict (X z)) :=
    supported_unit_intensity hv X hx hZ hp hsupp hφ sφ nφ uφ
  simp only [he,he'] at hlim
  let Z := fun z => Measure.count.restrict (X z)
  have hupp : intensity μ Z ≤ density V :=
    (saturation_intensity hv hZ hp (hsupp.mono fun z hz => ⟨X z,rfl,hz⟩)).1
  have hlo' : density V ≤ intensity μ Z := by
    by_contra! hlt
    have hd : 0 < (density V - intensity μ Z) / 2 := half_pos (sub_pos.mpr hlt)
    have hb : density V - (density V - intensity μ Z) / 2 ≤ intensity μ Z :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hlo _ hd)
    linarith
  have heq := le_antisymm hupp hlo'
  exact ⟨heq,heq ▸ (show Tendsto R atTop (𝓝 (intensity μ Z)) from hlim)⟩

#print axioms identify_cluster_intensity

#print axioms supported_one_integrable
#print axioms supported_unit_intensity
end Paper2.Period
