import Mathlib

/-!
# Diagonal selection from intervals of orientation averages

For each fixed template the candidate expectations eventually lie near the
interval spanned by all orientations. Different tests may use different
endpoints. A single index works for the first finitely many tests and the
intensity together. No convergence rate uniform in the template is needed.
-/

open Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1200000

theorem component_diagonal {Q : Type} (U : ℕ → ℕ → Q → ℝ) (b : ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℝ) (D : ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (hu : ∀ i, TendstoUniformly (fun l q => U l i q) (fun _ => b i) atTop)
    (hr : ∀ l, Tendsto (R l) atTop (𝓝 (D l)))
    (he : ∀ l i, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ q r : Q,
      U l i q - ε ≤ F l j i ∧ F l j i ≤ U l i r + ε) :
    ∃ j : ℕ → ℕ, (∀ l, l ≤ j l) ∧
      Tendsto (fun l => R l (j l) - D l) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun l => F l (j l) i) atTop (𝓝 (b i)) := by
  classical
  let δ (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (l : ℕ) : 0 < δ l := by unfold δ; positivity
  have h (l : ℕ) : ∃ j : ℕ, l ≤ j ∧ |R l j - D l| < δ l ∧
      ∀ i ≤ l, ∃ q r : Q, U l i q - δ l ≤ F l j i ∧ F l j i ≤ U l i r + δ l := by
    have hfin : ∀ᶠ j in atTop, ∀ i ∈ Set.Iic l, ∃ q r : Q,
        U l i q - δ l ≤ F l j i ∧ F l j i ≤ U l i r + δ l :=
      (eventually_all_finite (Set.finite_Iic l)).mpr fun i _ => he l i _ (hp l)
    obtain ⟨j,hj,hR,hF⟩ := ((eventually_ge_atTop l).and
      ((Metric.tendsto_nhds.mp (hr l) _ (hp l)).and hfin)).exists
    exact ⟨j,hj,by simpa only [Real.dist_eq] using hR,fun i hi => hF i hi⟩
  choose j hj hR hF using h
  refine ⟨j,hj,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with l hl
    rw [Real.dist_eq,sub_zero]
    exact (hR l).trans hl
  · intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop i,hd.eventually (gt_mem_nhds (half_pos hε)),
      Metric.tendstoUniformly_iff.mp (hu i) _ (half_pos hε)] with l hi hl hU
    obtain ⟨q,r,hq,hr'⟩ := hF l i hi
    have hc (p : Q) : |b i - U l i p| < ε / 2 := by
      simpa only [Real.dist_eq] using hU p
    have h1 := abs_lt.mp (hc q)
    have h2 := abs_lt.mp (hc r)
    change δ l < ε / 2 at hl
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

#print axioms component_diagonal

end Paper2.Period
