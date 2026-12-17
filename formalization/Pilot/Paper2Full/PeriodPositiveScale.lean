import Pilot.Paper2Full.PeriodRescale

/-!
# Positive normalizing scales on the entire diagonal

Initial zero-intensity indices have no effect on convergence. Using the
identity there gives everywhere-defined bijections and the prescribed
intensity from the first positive tail onwards.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

theorem positive_scales {r : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hr : Tendsto r atTop (𝓝 ρ))
    {n : ℕ} (hn : 0 < n) :
    ∃ a : ℕ → ℝ, (∀ l, 0 < a l) ∧ Tendsto a atTop (𝓝 1) ∧
      ∀ᶠ l in atTop, 0 < r l ∧ r l / (a l)^n = ρ := by
  let a (l : ℕ) := if 0 < r l then dilution n ρ (r l) else 1
  have hp : ∀ᶠ l in atTop, 0 < r l := hr.eventually (lt_mem_nhds hρ)
  refine ⟨a,?_,?_,?_⟩
  · intro l
    unfold a
    split_ifs with h
    · exact (dilution_exact hn hρ h).1
    · exact zero_lt_one
  · apply (dilution_limit (n := n) hρ hr).congr'
    filter_upwards [hp] with l hl
    exact (if_pos hl).symm
  · filter_upwards [hp] with l hl
    unfold a
    rw [if_pos hl]
    exact ⟨hl,(dilution_exact hn hρ hl).2⟩

#print axioms positive_scales

end Paper2.Period
