import Pilot.Paper2Full.PeriodUniform
import Pilot.Paper2Full.PeriodPhase

/-!
# Uniform convergence of phase averages for compact families

A single compactly supported majorant bounds the contribution of all
ordered tuples. Convergence for that one extra factorial test suffices to
pass from pointwise to uniform convergence over a compact parameter space.
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2200000

variable {d p k Q : Type} [Fintype d] [DecidableEq d] [Fintype p] [Fintype k]

theorem factorial_difference {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {u : d → ℝ} (hu : u ∈ Icc (0 : d → ℝ) 1)
    {K : Set (k → d → ℝ)} (hk : IsCompact K) {δ : ℝ}
    (f g H : (k → d → ℝ) → ℝ)
    (hs : ∀ x, x ∉ K → f x = 0 ∧ g x = 0 ∧ H x = 0)
    (h : ∀ x, |f x - g x| ≤ H x * δ) :
    |factorial f V u - factorial g V u| ≤ factorial H V u * δ := by
  classical
  let C : Set (d → ℝ) := ⋃ i : k, (fun x : k → d → ℝ => x i) '' K
  have hc : IsCompact C := isCompact_iUnion fun i => hk.image (continuous_apply i)
  obtain ⟨s,hs'⟩ := finite_window hv hc
  let t := Finset.univ.image (fun a : k → ↥s => fun i => (a i).val)
  let G := fun (F : (k → d → ℝ) → ℝ) (a : k → p × (d → ℤ)) =>
    if Function.Injective a then F (point V u ∘ a) else 0
  have hsum (F : (k → d → ℝ) → ℝ) (hF : ∀ x, x ∉ K → F x = 0) :
      factorial F V u = ∑ a ∈ t, G F a := by
    unfold factorial
    apply tsum_eq_sum
    intro a ha
    split_ifs
    · apply hF
      intro hx
      have hm (i : k) : a i ∈ s := hs'.self_of_nhds u hu (a i)
        (mem_iUnion.mpr ⟨i,_,hx,rfl⟩)
      exact ha (Finset.mem_image.mpr ⟨fun i => ⟨a i,hm i⟩,Finset.mem_univ _,rfl⟩)
    · rfl
  rw [hsum f (fun x hx => (hs x hx).1), hsum g (fun x hx => (hs x hx).2.1),
    hsum H (fun x hx => (hs x hx).2.2), ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro a _
  by_cases ha : Function.Injective a
  · simpa only [G, if_pos ha] using h (point V u ∘ a)
  · simp only [G, if_neg ha, sub_self, abs_zero, zero_mul, le_refl]

variable [TopologicalSpace Q] [CompactSpace Q]

theorem uniform_phase_limit {m : ℕ → ℕ} (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ)
    (hv : ∀ l, IsUnit (basis (V l)).det)
    {K : Set (k → d → ℝ)} (hk : IsCompact K)
    (f : Q → (k → d → ℝ) → ℝ) (hf : Continuous f.uncurry)
    (hs : ∀ q x, x ∉ K → f q x = 0)
    (g : ℝ → ℝ) (hgc : Continuous g) (hg : ∀ a b, |g a - g b| ≤ |a - b|)
    (H : (k → d → ℝ) → ℝ) (hH : Continuous H) (hHc : HasCompactSupport H)
    (hH0 : ∀ x, 0 ≤ H x) (hH1 : ∀ x ∈ K, 1 ≤ H x)
    {b c : ℝ} (hbound : Tendsto (fun l => average H id (V l)) atTop (𝓝 c))
    (hlim : ∀ q, Tendsto (fun l => average (f q) g (V l)) atTop (𝓝 b)) :
    TendstoUniformly (fun l q => average (f q) g (V l)) (fun _ => b) atTop := by
  classical
  have hfc (q : Q) : Continuous (f q) := hf.comp (continuous_const.prodMk continuous_id)
  have hfs (q : Q) : HasCompactSupport (f q) := by
    apply hk.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hs q x hn)) hk.isClosed
  have hi (l : ℕ) (q : Q) := integrable_phase (hv l) (hfc q) (hfs q) hgc
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C := |c| + 1
  have hC : 0 < C := by unfold C; positivity
  have hc : c < C := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  let δ := (ε / 2) / C
  have hδ : 0 < δ := div_pos (half_pos hε) hC
  obtain ⟨t,ht⟩ := compact_kernel_net hk hf hδ
  have hfin : ∀ᶠ l in atTop, ∀ q ∈ (t : Set Q), dist (average (f q) g (V l)) b < ε/2 :=
    (eventually_all_finite t.finite_toSet).mpr fun q _ =>
      Metric.tendsto_nhds.mp (hlim q) _ (half_pos hε)
  filter_upwards [hfin,hbound.eventually (gt_mem_nhds hc)] with l hl hB
  intro q
  obtain ⟨r,hr,hqr⟩ := ht q
  have hdiff (x : k → d → ℝ) : |f q x - f r x| ≤ H x * δ := by
    by_cases hx : x ∈ K
    · exact (hqr x hx).le.trans (le_mul_of_one_le_left hδ.le (hH1 x hx))
    · rw [hs q x hx, hs r x hx, sub_self, abs_zero]
      exact mul_nonneg (hH0 x) hδ.le
  have hd : dist (average (f q) g (V l)) (average (f r) g (V l)) ≤ ε/2 := by
    rw [dist_eq_norm,average,average,← integral_sub (hi l q) (hi l r)]
    have hmajor : (∫ u in Icc (0 : d → ℝ) 1, factorial H (V l) u * δ ∂volume) ≤ ε/2 := by
      rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (show average H id (V l) ≤ C from le_of_lt hB) hδ.le).trans
        (mul_div_cancel₀ _ hC.ne').le
    refine le_trans ?_ hmajor
    apply norm_integral_le_of_norm_le ((integrable_phase (hv l) hH hHc continuous_id).mul_const δ)
    filter_upwards [ae_restrict_mem (show MeasurableSet (Icc (0 : d → ℝ) 1) from measurableSet_Icc)] with u hu
    rw [Real.norm_eq_abs]
    apply (hg _ _).trans
    apply factorial_difference (hv l) hu (hk.union hHc) _ _ _ _ hdiff
    intro x hx
    have hn : x ∉ K := fun h => hx (Or.inl h)
    exact ⟨hs q x hn, hs r x hn, Classical.byContradiction fun h => hx (Or.inr (subset_tsupport H h))⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_triangle _ (average (f r) g (V l)) _) (by linarith [hl r hr])

#print axioms factorial_difference
#print axioms uniform_phase_limit

end Paper2.Period
