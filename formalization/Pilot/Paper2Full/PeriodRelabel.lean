import Pilot.Paper2Full.PeriodFirst

/-!
# Canonically sized motifs and diagonal convergence

Each empirical motif is indexed by a dependent sum of point sets. Replacing
the indices with consecutive integers does not change any observation. The
first test with unit integral is used to exclude small motifs before the
generic perturbation.
-/

open Matrix Set Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000

variable {d k p q ι : Type} [Fintype d] [DecidableEq d] [Fintype p] [Fintype k]

def renumber (e : q ≃ p) (V : Matrix d (d ⊕ p) ℝ) : Matrix d (d ⊕ q) ℝ :=
  V.submatrix id (Sum.map id e)

omit [DecidableEq d] [Fintype p] in
theorem renumber_factorial (e : q ≃ p) (V : Matrix d (d ⊕ p) ℝ) (u : d → ℝ)
    (f : (k → d → ℝ) → ℝ) : factorial f (renumber e V) u = factorial f V u := by
  classical
  let a := e.prodCongr (Equiv.refl (d → ℤ))
  let E := Equiv.arrowCongr (Equiv.refl k) a
  unfold factorial
  rw [← E.tsum_eq]
  apply tsum_congr
  intro b
  have h : Function.Injective (E b) ↔ Function.Injective b :=
    ⟨fun he _ _ h => he (congrArg a h), fun hb => a.injective.comp hb⟩
  simp only [h]
  rfl

omit [DecidableEq d] [Fintype p] in
theorem renumber_average (e : q ≃ p) (V : Matrix d (d ⊕ p) ℝ)
    (f : (k → d → ℝ) → ℝ) (g : ℝ → ℝ) : average f g (renumber e V) = average f g V := by
  simp only [average, renumber_factorial]

theorem first_test_sites {m : ℕ} (j : Fin m) (he : m = 1)
    {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) {f : (Fin m → d → ℝ) → ℝ}
    (hf : ∀ y, f y = φ (y j)) {ρ δ : ℝ}
    (h : |average f id V - ρ| < δ) (hl : 2 < (ρ - δ) * |(basis V).det|) :
    3 ≤ Fintype.card p := by
  subst m
  have hj : j = 0 := Subsingleton.elim _ _
  rw [funext hf, hj] at h
  exact three_sites hv hc hs hu h hl

/-- A sufficiently accurate array with large cell volume produces a generic
period and motif matrix of the required size without changing the tolerance. -/
theorem generic_sample [Finite ι] {n : ι → ℕ}
    {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, Continuous (g i)) (target : ι → ℝ) {δ : ℝ}
    (h : ∀ i, |average (f i) (g i) V - target i| < δ)
    (i : ι) (j : Fin (n i)) (he : n i = 1)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) (hφ : ∀ y, f i y = φ (y j)) (hid : g i = id)
    (hl : 2 < (target i - δ) * |(basis V).det|) :
    ∃ m : ℕ, 3 ≤ m ∧ ∃ W : Matrix d (d ⊕ Fin m) ℝ,
      generic W ∧ IsUnit (basis W).det ∧ ∀ l, |average (f l) (g l) W - target l| < δ := by
  classical
  have hi := h i
  rw [hid] at hi
  have hm := first_test_sites j he hv hc hs hu hφ hi hl
  let e := (Fintype.equivFin p).symm
  let U := renumber e V
  have hU : IsUnit (basis U).det := hv
  have hclose (l : ι) : |average (f l) (g l) U - target l| < δ := by
    unfold U
    rw [renumber_average]
    exact h l
  obtain ⟨W,_,hW,hdet,hw⟩ := generic_approximation hU (U := Set.univ) univ_mem
    f g hf hfc hg target (fun _ => δ) hclose
  exact ⟨_,hm,W,hW,hdet,hw⟩

/-- A countable family is recovered from simultaneous finite approximations.
The number of motif points is allowed to depend on the stage. -/
theorem countable_templates {n : ℕ → ℕ}
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ℕ → ℝ → ℝ) (b : ℕ → ℝ)
    (h : ∀ (l : ℕ) (ε : ℝ), 0 < ε → ∃ m : ℕ, 3 ≤ m ∧ ∃ V : Matrix d (d ⊕ Fin m) ℝ,
      generic V ∧ IsUnit (basis V).det ∧ ∀ i ≤ l, |average (f i) (g i) V - b i| < ε) :
    ∃ (m : ℕ → ℕ) (W : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ i, Tendsto (fun l => average (f i) (g i) (W l)) atTop (𝓝 (b i)) := by
  classical
  have H (l : ℕ) := h l (1 / ((l : ℝ) + 1)) (by positivity)
  choose m hm W hw hd hc using H
  refine ⟨m,W,fun l => ⟨hm l,hw l,hd l⟩,?_⟩
  intro i
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop i,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with l hl he
  rw [Real.dist_eq]
  exact (hc l i hl).trans he

#print axioms renumber
#print axioms renumber_factorial
#print axioms renumber_average
#print axioms first_test_sites
#print axioms generic_sample
#print axioms countable_templates

end Paper2.Period
