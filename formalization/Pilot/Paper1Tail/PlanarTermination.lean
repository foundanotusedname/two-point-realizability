import Pilot.Paper1Tail.PlanarPaths
import Pilot.Paper3Full.PoissonDiffuse
import Mathlib.Analysis.SpecificLimits.Normed

/-! Simultaneous local termination and the almost sure maximality of the
thinned subset in a countable bounded-degree graph. -/
open MeasureTheory Filter Paper1Full.Resampling Paper1Phase.FluxReal
noncomputable section
namespace Paper1Tail.Planar
attribute [local instance] Paper1Phase.FluxReal.uniform_prob
variable {I : Type} (N : I → Finset I) (E : I → I → Prop) (A : I → Prop)
    (hne : ∀ x y, A x → E x y → A y → y ∈ N x) {D : ℕ} (hD : ∀ x, (N x).card ≤ D)
include hne hD

theorem finite_search_ae (x : I) : ∀ᵐ r ∂iid uniform I, ∃ n, ¬descends E A r n x := by
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hd := (Real.summable_pow_div_factorial (D:ℝ)).tendsto_atTop_zero
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hd ?_) measureReal_nonneg
  refine Eventually.of_forall fun n => le_trans (b:=(iid uniform I).real {r | descends E A r n x})
    (measureReal_mono ?_) ((path_bound N E A hne hD n x).trans ?_)
  · exact fun r hr => Classical.byContradiction fun h => hr ⟨n,h⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

omit hne hD in
theorem priority_ae [Countable I] : ∀ᵐ r ∂iid uniform I, Function.Injective r := by
  have h : NoAtoms (uniform.map id) := by
    rw [Measure.map_id]
    unfold uniform
    infer_instance
  exact Paper3.PoissonDiffuse.ae_injective (fun _ : I => uniform) id measurable_id
    (measurableSet_eq_fun measurable_fst measurable_snd) (fun _ => h)

theorem net_ae [Countable I] (hs : ∀ x y, E x y → E y x) :
    ∀ᵐ r ∂iid uniform I, (∀ x, ∃ n, ¬descends E A r n x) ∧
    (∀ x y, chosen E A r x → chosen E A r y → x ≠ y → ¬E x y) ∧
    (∀ x, A x → chosen E A r x ∨ ∃ y, E x y ∧ chosen E A r y) := by
  have h : ∀ᵐ r ∂iid uniform I, ∀ x, ∃ n, ¬descends E A r n x :=
    ae_all_iff.mpr (finite_search_ae N E A hne hD)
  filter_upwards [h,priority_ae] with r hr hi
  exact ⟨hr,fun _ _ => greedy_separated E A r hs hi,fun x hx => greedy_cover E A r hx (hr x)⟩

#print axioms finite_search_ae
#print axioms priority_ae
#print axioms net_ae
end Paper1Tail.Planar
end
