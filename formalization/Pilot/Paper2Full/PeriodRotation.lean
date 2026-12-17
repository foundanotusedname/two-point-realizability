import Pilot.Paper2Full.PeriodOrthogonal
import Pilot.Paper2Full.PeriodUniformPhase

/-!
# Uniform orientation estimates for the two types of test

The bound for the common support is obtained by a compactly supported
continuous majorant. The Laplace transform is extended only during the
estimate. Nonnegative kernels imply equality with the actual Laplace test.
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2000000

variable {d k p : Type} [Fintype d] [DecidableEq d] [Fintype k] [Fintype p]

omit [DecidableEq d] [Fintype p] in
theorem laplace_extension (f : (k → d → ℝ) → ℝ) (hn : ∀ x, 0 ≤ f x)
    (V : Matrix d (d ⊕ p) ℝ) :
    average f (fun a => Real.exp (-(max a 0))) V = average f (fun a => Real.exp (-a)) V := by
  classical
  have h (u : d → ℝ) : 0 ≤ factorial f V u := by
    unfold factorial
    exact tsum_nonneg fun a => by split_ifs <;> first | exact hn _ | exact le_rfl
  unfold average
  exact congrArg (fun F : (d → ℝ) → ℝ => ∫ u in Icc (0 : d → ℝ) 1, F u ∂volume)
    (funext fun u => by simp only [max_eq_left (h u)])

theorem uniform_rotations {m : ℕ → ℕ} (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ)
    (hv : ∀ l, IsUnit (basis (V l)).det)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (g : ℝ → ℝ) (hg : g = id ∨ ((∀ x, 0 ≤ f x) ∧ g = fun a => Real.exp (-a)))
    (hb : ∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      ∃ c : ℝ, Tendsto (fun l => average H id (V l)) atTop (𝓝 c))
    {b : ℝ} (hlim : ∀ Q, Tendsto (fun l => average (rotated f Q) g (V l)) atTop (𝓝 b)) :
    TendstoUniformly (fun l Q => average (rotated f Q) g (V l)) (fun _ => b) atTop := by
  letI := compact_orientations d
  obtain ⟨K,hK,hzero⟩ := rotated_support hs
  obtain ⟨H,hH,_,hHc,hpos⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  obtain ⟨c,hc⟩ := hb H H.continuous hHc (fun x => (hpos x).1)
  have hstep (G : ℝ → ℝ) (hcG : Continuous G) (hG : ∀ a b, |G a - G b| ≤ |a - b|)
      (he : ∀ Q l, average (rotated f Q) G (V l) = average (rotated f Q) g (V l)) :
      TendstoUniformly (fun l Q => average (rotated f Q) g (V l)) (fun _ => b) atTop := by
    have ht (Q : Orientation d) : Tendsto (fun l => average (rotated f Q) G (V l)) atTop (𝓝 b) := by
      simpa only [he] using hlim Q
    have hu := uniform_phase_limit V hv hK (rotated f) (continuous_rotated hf) hzero G hcG hG
      H H.continuous hHc (fun x => (hpos x).1) (fun x hx => ge_of_eq (hH hx)) hc ht
    simpa only [he] using hu
  rcases hg with rfl | ⟨hn,rfl⟩
  · exact hstep id continuous_id (fun _ _ => le_rfl) (fun _ _ => rfl)
  · exact hstep (fun a => Real.exp (-(max a 0))) (by fun_prop) laplace_contraction
      (fun Q l => laplace_extension _ (fun x => hn _) (V l))

#print axioms laplace_extension
#print axioms uniform_rotations

end Paper2.Period
