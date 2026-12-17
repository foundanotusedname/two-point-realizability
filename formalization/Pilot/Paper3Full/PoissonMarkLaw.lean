import Pilot.Paper3Full.PoissonMarkedSum
import Pilot.Paper3Full.PoissonEdgeProduct

/-! Integrate the actual pass and edge tests, conditional on all proposals. -/
open MeasureTheory Paper3.PoissonSweep Paper3.PoissonSimple Set
open scoped ENNReal
noncomputable section
namespace Paper3.PoissonMarked
variable {E : Type} {p : E → ℝ} {g : E → E → ℝ}

theorem test_meas (ω : Table E) (s : Slot ω) : MeasurableSet {u | test p g ω s u} := by
  change MeasurableSet ({u : Marks | 1 - p (point ω s) ≤ u (none,key s)} ∩
    {u | ∀ t : Slot ω, 1 - g (point ω s) (point ω t) ≤ u (some (key t),key s)})
  rw [Set.setOf_forall]
  exact ((measurable_pi_apply (none,key s)) measurableSet_Ici).inter
    (MeasurableSet.iInter fun t => (measurable_pi_apply (some (key t),key s)) measurableSet_Ici)

theorem kept_meas (ω : Table E) (s : Slot ω) : Measurable (kept p g ω s) :=
  measurable_const.indicator (test_meas ω s)

theorem test_single (hp : ∀ x, p x ∈ Icc 0 1) (hg : ∀ a x, g a x ∈ Icc 0 1)
    (ω : Table E) (s : Slot ω) :
    (∫⁻ u, kept p g ω s u ∂marks) =
      ENNReal.ofReal (p (point ω s)) * ENNReal.ofReal (tableProduct (g (point ω s)) ω) := by
  unfold kept
  rw [lintegral_indicator (test_meas ω s),setLIntegral_one,← ENNReal.ofReal_mul (hp _).1]
  exact PoissonEdges.key_survival ω (key_inj ω) (key s) (hg _) (hp _)

theorem test_pair (hp : ∀ x, p x ∈ Icc 0 1) (hg : ∀ a x, g a x ∈ Icc 0 1)
    (ω : Table E) (s t : Slot ω) (hst : key s ≠ key t) :
    (∫⁻ u, kept p g ω s u * kept p g ω t u ∂marks) =
      ENNReal.ofReal (p (point ω s) * p (point ω t)) * ENNReal.ofReal
        (tableProduct (g (point ω s)) ω * tableProduct (g (point ω t)) ω) := by
  classical
  let A := {u | test p g ω s u ∧ test p g ω t u}
  have hm : MeasurableSet A := (test_meas ω s).inter (test_meas ω t)
  have hx (u : Marks) : kept p g ω s u * kept p g ω t u = A.indicator (fun _ => (1:ℝ≥0∞)) u := by
    by_cases hs : test p g ω s u <;> by_cases ht : test p g ω t u <;>
      simp [kept,A,Set.indicator_apply,hs,ht]
  simp_rw [hx]
  rw [lintegral_indicator hm,setLIntegral_one,← ENNReal.ofReal_mul (mul_nonneg (hp _).1 (hp _).1)]
  refine (PoissonEdges.key_pair_survival ω (key_inj ω) hst (hg (point ω s)) (hg (point ω t))
    (hp (point ω s)) (hp (point ω t))).trans ?_
  apply congrArg ENNReal.ofReal
  ring

#print axioms test_meas
#print axioms kept_meas
#print axioms test_single
#print axioms test_pair
end Paper3.PoissonMarked
end
