import Pilot.Paper2Full.CanonicalNormalizer

/-! Strict positivity for the free canonical normalizer at arbitrary count. -/
open MeasureTheory Paper2.FiniteGNZ Paper2.WindowGNZ
open scoped ENNReal
noncomputable section
namespace Paper2.Canonical
variable {E : Type} [MeasurableSpace E]

theorem free_canonical (μ : Measure E) [IsFiniteMeasure μ] (hm : 0 < μ Set.univ) (n : ℕ) :
    (0 < ∫⁻ x, weight (fun _ => 1) (fun _ _ => 1) x ∂tuples μ n) ∧
    (∫⁻ x, weight (fun _ => 1) (fun _ _ => 1) x ∂tuples μ n) ≠ ∞ := by
  simp only [free_weight,lintegral_one]
  refine ⟨?_,measure_ne_top _ _⟩
  rw [tuples,Measure.pi_univ]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => hm.ne')

#print axioms free_canonical
end Paper2.Canonical
end
