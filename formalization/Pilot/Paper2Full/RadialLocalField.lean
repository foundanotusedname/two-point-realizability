import Pilot.Paper2Full.BoltzmannCampbell

/-! A jointly measurable insertion field on the entire raw measure space.
Assigning zero to non-locally finite measures respects the multiplicative
rule, since adding finitely many atoms cannot restore local finiteness. -/
open Metric MeasureTheory Set Paper2.FiniteGNZ Paper2.WindowGNZ Paper3.PoissonMarked
open scoped Classical ENNReal
noncomputable section
namespace Paper2.Selection
set_option maxHeartbeats 2500000
variable {d : ℕ}

theorem window_local_locus (d : ℕ) :
    MeasurableSet {ξ : Measure (Space d) | IsLocallyFiniteMeasure ξ} := by
  let B (n : ℕ) := Metric.ball (0 : Space d) (n:ℝ)
  have hB (n : ℕ) : MeasurableSet {ξ : Measure (Space d) | ξ (B n) < ∞} :=
    measurableSet_lt (Measure.measurable_coe measurableSet_ball) measurable_const
  have he (ξ : Measure (Space d)) : IsLocallyFiniteMeasure ξ ↔ ∀ n, ξ (B n) < ∞ := by
    constructor
    · intro h n
      exact measure_ball_lt_top
    · intro h
      constructor
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
      exact ⟨B n,Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hn),h n⟩
  simp_rw [he,setOf_forall]
  exact MeasurableSet.iInter hB

theorem locally_finite_of_fill {η : Measure (Space d)} {n : ℕ} (x : Fin n → Space d)
    (h : IsLocallyFiniteMeasure (fill η x)) : IsLocallyFiniteMeasure η := by
  constructor
  intro a
  obtain ⟨B,hB,hf⟩ := (fill η x).finiteAt_nhds a
  refine ⟨B,hB,lt_of_le_of_lt ?_ hf⟩
  rw [fill,Measure.add_apply]
  exact le_add_right le_rfl

theorem measurable_field_extension
    {U : Measure (Space d) → Space d → ℝ≥0∞} {K : Space d → Space d → ℝ≥0∞}
    (hv : ∃ V : Measure (Space d) × Space d → ℝ≥0∞, Measurable V ∧
      ∀ ξ, IsLocallyFiniteMeasure ξ → ∀ a, V (ξ,a) = U ξ a)
    (hu : ∀ (η : Measure (Space d)) (k : ℕ) (x : Fin k → Space d) a,
      U (fill η x) a = insertion (U η) K a x)
    (bu : ∀ η a, U η a ≤ 1) :
    ∃ W : Measure (Space d) → Space d → ℝ≥0∞, Measurable (Function.uncurry W) ∧
      (∀ η, IsLocallyFiniteMeasure η → W η = U η) ∧ (∀ η a, W η a ≤ 1) ∧
      ∀ (η : Measure (Space d)) (k : ℕ) (x : Fin k → Space d) a,
        W (fill η x) a = insertion (W η) K a x := by
  obtain ⟨V,hV,eV⟩ := hv
  let A := {p : Measure (Space d) × Space d | IsLocallyFiniteMeasure p.1}
  have ha : MeasurableSet A := measurable_fst (window_local_locus d)
  let W (η : Measure (Space d)) (a : Space d) := A.indicator V (η,a)
  have hw (η : Measure (Space d)) (hη : IsLocallyFiniteMeasure η) : W η = U η := by
    funext a
    exact (indicator_of_mem (show (η,a) ∈ A from hη) V).trans (eV η hη a)
  have hz (η : Measure (Space d)) (hη : ¬IsLocallyFiniteMeasure η) (a : Space d) : W η a = 0 :=
    indicator_of_not_mem (show (η,a) ∉ A from hη) V
  refine ⟨W,hV.indicator ha,hw,?_,?_⟩
  · intro η a
    by_cases hη : IsLocallyFiniteMeasure η
    · rw [hw η hη]
      exact bu η a
    · rw [hz η hη]
      exact zero_le _
  · intro η n x a
    by_cases hη : IsLocallyFiniteMeasure η
    · rw [hw _ (fill_finite hη x),hw η hη,hu]
    · rw [hz _ (mt (locally_finite_of_fill x) hη),insertion,hz η hη,zero_mul]

theorem repulsive_factor_le (a : ℝ≥0∞) : factor a 0 ≤ 1 := by
  unfold factor
  split_ifs
  · exact zero_le _
  · have h : Real.exp ((0:ℝ≥0∞).toReal - a.toReal) ≤ 1 := by
      rw [Real.exp_le_one_iff,ENNReal.toReal_zero]
      exact sub_nonpos.mpr ENNReal.toReal_nonneg
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

#print axioms window_local_locus
#print axioms locally_finite_of_fill
#print axioms measurable_field_extension
#print axioms repulsive_factor_le
end Paper2.Selection
end
