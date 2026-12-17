import Pilot.Paper2Full.PeriodCountingLaw

/-!
# Compact count estimates in coordinates

A bound for the extended fourth moment on the law of a counting measure
passes to the real fourth moment of the coordinate set. Each compact set
uses its own bound. The same argument works for any natural power.
-/

open Set MeasureTheory Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2000000
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem coordinate_count (X : Set (Fin d → ℝ))
    (hx : ∀ K : Set (Fin d → ℝ), IsCompact K → (X ∩ K).Finite)
    {K : Set (Fin d → ℝ)} (hk : IsCompact K) :
    (coordinateConfig X hx).val ((EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' K) =
      ((X ∩ K).ncard : ℝ≥0∞) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hfin : (e ⁻¹' (X ∩ K)).Finite := (hx K hk).preimage e.injective.injOn
  change (Measure.count.restrict (e ⁻¹' X)) (e ⁻¹' K) = _
  rw [Measure.restrict_apply (hk.measurableSet.preimage e.continuous.measurable),
    inter_comm,← preimage_inter,Measure.count_apply_finite _ hfin,
    ← Set.ncard_eq_toFinset_card _ hfin,
    Set.ncard_preimage_of_injective_subset_range e.injective (by rw [e.surjective.range_eq]; exact subset_univ _)]

theorem coordinate_count_power (X : Ω → Set (Fin d → ℝ))
    (hx : ∀ ω, ∀ K : Set (Fin d → ℝ), IsCompact K → (X ω ∩ K).Finite)
    (hm : Measurable (fun ω => (coordinateConfig (X ω) (hx ω)).val))
    {K : Set (Fin d → ℝ)} (hk : IsCompact K) (k : ℕ) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hb : (∫⁻ ξ, (ξ ((EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' K))^k
      ∂μ.map (fun ω => (coordinateConfig (X ω) (hx ω)).val)) ≤ B) :
    Integrable (fun ω => ((X ω ∩ K).ncard : ℝ)^k) μ ∧
      (∫ ω, ((X ω ∩ K).ncard : ℝ)^k ∂μ) ≤ B.toReal := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let F (ξ : Measure (Space d)) := (ξ (e ⁻¹' K))^k
  let G (ω : Ω) := F (coordinateConfig (X ω) (hx ω)).val
  have hf : Measurable F :=
    (Measure.measurable_coe (hk.measurableSet.preimage e.continuous.measurable)).pow_const _
  have hg : Measurable G := hf.comp hm
  have hl : (∫⁻ ω, G ω ∂μ) ≤ B := by
    rw [lintegral_map hf hm] at hb
    exact hb
  have ht : (∫⁻ ω, G ω ∂μ) ≠ ∞ := ne_top_of_le_ne_top hB hl
  have he : (fun ω => ((X ω ∩ K).ncard : ℝ)^k) = fun ω => (G ω).toReal := by
    funext ω
    change _ = ((coordinateConfig (X ω) (hx ω)).val (e ⁻¹' K) ^ k).toReal
    rw [coordinate_count _ _ hk,ENNReal.toReal_pow,ENNReal.toReal_natCast]
  rw [he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hg.aemeasurable ht,?_⟩
  rw [integral_toReal hg.aemeasurable (ae_lt_top hg ht)]
  exact ENNReal.toReal_mono hB hl

theorem coordinate_fourth {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)]
    (P : ∀ n, Measure (Ξ n)) (Y : ∀ n, Ξ n → Set (Fin d → ℝ))
    (hy : ∀ n ω, ∀ K : Set (Fin d → ℝ), IsCompact K → (Y n ω ∩ K).Finite)
    (hm : ∀ n, Measurable (fun ω => (coordinateConfig (Y n ω) (hy n ω)).val))
    (h4 : ∀ C : Set (Space d), IsCompact C → ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
      (∫⁻ ξ, (ξ C)^4 ∂(P n).map (fun ω => (coordinateConfig (Y n ω) (hy n ω)).val)) ≤ B) :
    ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, ∀ n,
      Integrable (fun ω => ((Y n ω ∩ K).ncard : ℝ)^4) (P n) ∧
      (∫ ω, ((Y n ω ∩ K).ncard : ℝ)^4 ∂P n) ≤ B := by
  intro K hk
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have he : e ⁻¹' K = e.symm '' K := by
    ext x
    constructor
    · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
    · rintro ⟨y,hy',rfl⟩
      exact show e (e.symm y) ∈ K by rw [e.apply_symm_apply]; exact hy'
  have hc : IsCompact (e ⁻¹' K) := by rw [he]; exact hk.image e.symm.continuous
  obtain ⟨B,hB,hb⟩ := h4 _ hc
  exact ⟨B.toReal,fun n => coordinate_count_power (Y n) (hy n) (hm n) hk 4 hB (hb n)⟩

#print axioms coordinate_count
#print axioms coordinate_count_power
#print axioms coordinate_fourth

end Paper2.Period
