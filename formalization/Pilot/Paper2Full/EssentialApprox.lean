import Pilot.Paper2Full.TargetKernel
import Mathlib.MeasureTheory.Function.EssSup

/-! The extended essential supremum may be infinite at initial indices. -/
open MeasureTheory Filter Paper3.PoissonMarked
open scoped ENNReal Topology
noncomputable section
namespace Paper2.WindowGNZ
variable {d : ℕ}

def uniformError (g G : Space d → ℝ) := essSup (fun u => ENNReal.ofReal |g u - G u|) volume

theorem essential_errors {g : ℕ → Space d → ℝ} {G : Space d → ℝ}
    (h : Tendsto (fun n => uniformError (g n) G) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ δ n) ∧
      ∀ᶠ n in atTop, ∀ᵐ u ∂volume, |g n u - G u| ≤ δ n := by
  refine ⟨fun n => (uniformError (g n) G).toReal,?_,fun _ => ENNReal.toReal_nonneg,?_⟩
  · simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · filter_upwards [h.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn
    have he : ∀ᵐ u ∂volume, ENNReal.ofReal |g n u - G u| ≤ uniformError (g n) G := by
      unfold uniformError
      exact ENNReal.ae_le_essSup (fun u => ENNReal.ofReal |g n u - G u|)
    filter_upwards [he] with u hu
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hn.ne hu

#print axioms essential_errors
end Paper2.WindowGNZ
end
