import Pilot.Paper1Full.TorusEstimate
import Pilot.Paper1Full.LocalFill
import Pilot.Paper1Full.TorusAnchors

/-! Matching order for block factors of every fixed positive density. -/
open MeasureTheory ProbabilityTheory Filter Finset Paper1Phase.FluxReal
open Paper1Full.Resampling Paper1Full.AnchorDensity Paper1Full.LocalFill
noncomputable section
namespace Paper1Full.BlockUpper
local instance : IsProbabilityMeasure uniform := uniform_prob
variable {d l : ℕ}
abbrev labels := uniformMark.prod uniform

theorem estimate (d : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (hl : 0 < l) :
    density labels (rule (d:=d) φ hl) = φ ∧
    susceptibility labels (center (rule (d:=d) φ hl) φ) ≤ (4:ℝ)^d / (l:ℝ)^d / 4 := by
  let n : ℕ → ℕ := fun _ => 4*(2*l)+1
  have hn (i : ℕ) : 4*(2*l) < n i := Nat.lt_succ_self _
  letI : ∀ i : Fin d, NeZero (n i) := fun _ => ⟨Nat.succ_ne_zero _⟩
  have he := TorusAnchors.e_injective (d:=d) (l:=l) (n:=n) hn
  exact TorusEstimate.upper uniformMark n hn (rule (d:=d) φ hl) (rule_meas _ _)
    (fun j : cube d l => modMap n j.val) he (TorusAnchors.pick hl n)
    (TorusAnchors.used_measurable (d:=d) (n:=n) hl) _ (TorusAnchors.used_bound (d:=d) (n:=n) hl hn) h0 h1
    (fun w u i => rule_torus φ hl n he i w u)

theorem matching_upper (d : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (r : ℕ) (hr : 2 ≤ r) :
    ∃ (k : ℕ) (F : (box d k → ℝ × ℝ) → Bool) (χ : ℝ), k ≤ r ∧ Measurable F ∧
      density labels F = φ ∧
      Tendsto (fun m : ℕ => variance (count F (cube d m)) (iid labels (Grid d)) / (m:ℝ)^d)
        atTop (nhds χ) ∧ χ ≤ (16:ℝ)^d / ((r:ℝ)+1)^d := by
  let l := r/2
  have hl : 0 < l := by unfold l; omega
  obtain ⟨he,hb⟩ := estimate d h0 h1 hl
  let F := rule (d:=d) φ hl
  refine ⟨2*l,F,susceptibility labels (center F (density labels F)),by unfold l; omega,
    rule_meas _ _,he,cube_limit labels F (rule_meas _ _),?_⟩
  rw [show density labels F = φ from he]
  refine hb.trans ?_
  have hr' : (r:ℝ)+1 ≤ 4*l := by exact_mod_cast (show r+1 ≤ 4*l by unfold l; omega)
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  apply le_trans (b := (4:ℝ)^d / (l:ℝ)^d)
  · exact div_le_self (by positivity) (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

#print axioms estimate
#print axioms matching_upper
end Paper1Full.BlockUpper
end
