import Pilot.Paper1Tail.PivotalRun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.FunProp

/-! Measurability holds jointly in the input vector and the tape. Selecting
any fixed pair of fractional offsets is a measurable finite case split. -/
open MeasureTheory Finset Set
noncomputable section
namespace Paper1Tail.Pivotal
variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

theorem fractional_fiber {x : Ω → I → ℝ} (hx : Measurable x) (S : Finset I) :
    MeasurableSet {ω | fractional (x ω) = S} := by
  have he : {ω | fractional (x ω) = S} = ⋂ i : I, {ω | (0 < x ω i ∧ x ω i < 1) ↔ i ∈ S} := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff,fractional,Finset.mem_filter,
      Finset.mem_univ,true_and]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hi := (measurable_pi_apply i).comp hx
  have hm : MeasurableSet {ω | 0 < x ω i ∧ x ω i < 1} :=
    (measurableSet_lt measurable_const hi).inter (measurableSet_lt hi measurable_const)
  by_cases h : i ∈ S
  · simp only [h,iff_true]
    exact hm
  · simp only [h,iff_false]
    exact hm.compl

omit [Fintype I] in
theorem marked_measurable {x : Ω → I → ℝ} {t : Ω → ℝ} (hx : Measurable x) (ht : Measurable t)
    (p : Option (I × I)) : Measurable (fun ω => marked p (x ω) (t ω)) := by
  cases p with
  | none => exact hx
  | some p =>
    rcases p with ⟨i,j⟩
    have hi : Measurable (fun ω => x ω i) := (measurable_pi_apply i).comp hx
    have hj : Measurable (fun ω => x ω j) := (measurable_pi_apply j).comp hx
    have hu : Measurable (fun ω => up (x ω i) (x ω j)) := (measurable_const.sub hi).min hj
    have hd : Measurable (fun ω => down (x ω i) (x ω j)) := hi.min (measurable_const.sub hj)
    have hw : Measurable (fun ω => weight (x ω i) (x ω j)) := hd.div (hu.add hd)
    have hm (u : Bool) : Measurable (fun ω => update (x ω) i j u) := by
      apply measurable_pi_lambda
      intro k
      have hk := (measurable_pi_apply k).comp hx
      have he : Measurable (fun ω => delta (x ω i) (x ω j) u) := by
        cases u
        · exact hd.neg
        · exact hu
      exact hk.add (measurable_const.mul he)
    exact Measurable.ite (measurableSet_lt ht hw) (hm true) (hm false)

theorem step_measurable {x : Ω → I → ℝ} {t : Ω → ℝ} (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun ω => step (x ω) (t ω)) := by
  intro B hB
  have he : (fun ω => step (x ω) (t ω)) ⁻¹' B =
      ⋃ S : Finset I, {ω | fractional (x ω) = S} ∩ (fun ω => marked (select S) (x ω) (t ω)) ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq,step]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,he,h⟩ => he.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun S => (fractional_fiber hx S).inter (marked_measurable hx ht _ hB)

theorem run_measurable (n : ℕ) {x : Ω → I → ℝ} {t : Ω → Fin n → ℝ}
    (hx : Measurable x) (ht : Measurable t) : Measurable (fun ω => run n (x ω) (t ω)) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    simp only [run]
    exact ih (step_measurable hx ((measurable_pi_apply 0).comp ht))
      (measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp ht)

#print axioms fractional_fiber
#print axioms marked_measurable
#print axioms step_measurable
#print axioms run_measurable
end Paper1Tail.Pivotal
end
