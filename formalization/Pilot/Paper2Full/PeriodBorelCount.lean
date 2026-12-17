import Pilot.Paper2Full.PeriodOpenCount

/-! The raw counting measure is Borel measurable for the vague topology. -/
open Set Metric MeasureTheory Filter Topology Paper2.WindowGNZ Paper3.PoissonMarked
open scoped ENNReal
noncomputable section
namespace Paper2.Period
set_option maxHeartbeats 2800000
variable {d : ℕ} [MeasurableSpace (LocalConfig d)] [BorelSpace (LocalConfig d)]

theorem restricted_local_count (r : ℝ) (A : Set (Space d)) (hA : MeasurableSet A) :
    Measurable (fun ξ : LocalConfig d => ξ.val.restrict (ball 0 r) A) := by
  let D := ball (0 : Space d) r
  let M (ξ : LocalConfig d) := ξ.val.restrict D
  have hfin (ξ : LocalConfig d) : IsFiniteMeasure (M ξ) := by
    haveI : IsLocallyFiniteMeasure ξ.val := ξ.property
    constructor
    rw [show M ξ = ξ.val.restrict D from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall _ _).measure_lt_top
  have hU (U : Set (Space d)) (hu : IsOpen U) : Measurable (fun ξ => M ξ U) := by
    simp only [M,Measure.restrict_apply hu.measurableSet]
    exact (open_count_lowerSemicontinuous (hu.inter isOpen_ball)).measurable
  change Measurable (fun ξ => M ξ A)
  induction A, hA using MeasurableSpace.induction_on_inter
      (show _ = MeasurableSpace.generateFrom {s : Set (Space d) | IsOpen s} from BorelSpace.measurable_eq)
      isPiSystem_isOpen with
  | empty => simp
  | basic U hU' => exact hU U hU'
  | compl A hA ih =>
    have he (ξ : LocalConfig d) : M ξ Aᶜ = M ξ univ - M ξ A := by
      haveI := hfin ξ
      exact measure_compl hA (measure_ne_top _ _)
    simp only [he]
    exact (hU _ isOpen_univ).sub ih
  | iUnion A hd hm ih =>
    simp only [measure_iUnion hd hm]
    exact Measurable.ennreal_tsum ih

theorem measurable_config_val : Measurable (fun ξ : LocalConfig d => ξ.val) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  apply measurable_of_tendsto_metrizable (fun n : ℕ => restricted_local_count (n : ℝ) A hA)
  apply tendsto_pi_nhds.mpr
  intro ξ
  let U (n : ℕ) := A ∩ ball (0 : Space d) (n:ℝ)
  have hm : Monotone U := fun i j h x hx => ⟨hx.1,ball_subset_ball (show (i:ℝ) ≤ j by exact_mod_cast h) hx.2⟩
  have he : (⋃ n, U n) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,h,_⟩ := mem_iUnion.mp hx
      exact h
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
      exact mem_iUnion.mpr ⟨n,hx,mem_ball.mpr hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ξ.val) hm
  rw [he] at ht
  simp only [Measure.restrict_apply hA]
  exact ht

#print axioms restricted_local_count
#print axioms measurable_config_val
end Paper2.Period
