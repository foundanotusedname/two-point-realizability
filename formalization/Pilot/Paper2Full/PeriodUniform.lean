import Mathlib

/-!
# Uniform local test convergence over compact families

Paper 2, equation (uniform), lines 653–661. The parameter can index the full
orthogonal group. A finite subcover of the compact parameter space controls the
errors uniformly over the compact observation window. The local tuple counts
may be unbounded as long as their expectations are uniformly bounded.
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

variable {Q X Ω : Type} [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace X]
  [MeasurableSpace Ω] {ι : ℕ → Type}

/-- Continuous kernels over a compact parameter family have a common finite
net in the uniform norm on every compact window. -/
theorem compact_kernel_net {K : Set X} (hk : IsCompact K) {f : Q → X → ℝ}
    (hf : Continuous f.uncurry) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset Q, ∀ q : Q, ∃ r ∈ s, ∀ x ∈ K, |f q x - f r x| < δ := by
  have near (r : Q) : ∃ U : Set Q, IsOpen U ∧ r ∈ U ∧
      ∀ q ∈ U, ∀ x ∈ K, |f q x - f r x| < δ := by
    let A : Set (Q × X) := {z | |f z.1 z.2 - f r z.2| < δ}
    have hc : Continuous (fun z : Q × X => f r z.2) :=
      hf.comp (continuous_const.prodMk continuous_snd)
    have ho : IsOpen A := isOpen_lt (hf.sub hc).abs continuous_const
    have hs : ({r} : Set Q) ×ˢ K ⊆ A := by
      rintro ⟨q, x⟩ ⟨hq, _⟩
      have he : q = r := hq
      simpa [A, he] using hδ
    obtain ⟨U, V, hu, _, hru, hkv, hsub⟩ :=
      generalized_tube_lemma isCompact_singleton hk ho hs
    exact ⟨U, hu, hru rfl, fun q hq x hx => @hsub (q, x) ⟨hq, hkv hx⟩⟩
  choose U ho hu hclose using near
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun q _ => mem_iUnion.mpr ⟨q, hu q⟩)
  refine ⟨s, fun q => ?_⟩
  obtain ⟨r, hr, hq⟩ := mem_iUnion₂.mp (hs (mem_univ q))
  exact ⟨r, hr, hclose r q hq⟩

/-- A globally nonexpanding extension of the Laplace function from the positive
half-line. It agrees with the ordinary Laplace test for nonnegative kernels. -/
theorem laplace_contraction (a b : ℝ) :
    |Real.exp (-(max a 0)) - Real.exp (-(max b 0))| ≤ |a - b| := by
  have step (x y : ℝ) (h : x ≤ y) :
      Real.exp (-(max x 0)) - Real.exp (-(max y 0)) ≤ y - x := by
    let u := max x 0
    let v := max y 0
    have huv : u ≤ v := max_le_max h le_rfl
    have hg : v - u ≤ y - x := by
      unfold u v
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_left (hx.trans h)]
      · rw [max_eq_right hx]
        rcases le_total 0 y with hy | hy
        · rw [max_eq_left hy]
          linarith
        · rw [max_eq_right hy]
          linarith
    have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u - v))
      (Real.exp_pos (-u)).le
    rw [← Real.exp_add, show -u + (u - v) = -v by ring] at ht
    change Real.exp (-u) - Real.exp (-v) ≤ y - x
    nlinarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr huv)]
  have order (x y : ℝ) (h : x ≤ y) : Real.exp (-(max y 0)) ≤ Real.exp (-(max x 0)) :=
    Real.exp_le_exp.mpr (neg_le_neg (max_le_max h le_rfl))
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (order _ _ h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [step a b h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (order _ _ h)), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [step b a h]

/-- Average a transformed local sum over the phase variable. The finite index
set may depend on the realization and on the template index. -/
def windowMean (μ : Measure Ω) (s : ∀ l, Ω → Finset (ι l))
    (x : ∀ l, Ω → ι l → X) (f : Q → X → ℝ) (g : ℝ → ℝ) (l : ℕ) (q : Q) : ℝ :=
  ∫ ω, g (∑ a ∈ s l ω, f q (x l ω a)) ∂μ

/-- Uniform convergence of local statistics from convergence at each fixed
parameter and an expected local count bound. For signed factorial kernels take
`g = id`. Nonnegative Laplace tests use `laplace_contraction`. -/
theorem uniform_window_limit {μ : Measure Ω} {K : Set X} (hk : IsCompact K)
    (s : ∀ l, Ω → Finset (ι l)) (x : ∀ l, Ω → ι l → X)
    (hx : ∀ l ω, ∀ a ∈ s l ω, x l ω a ∈ K)
    {f : Q → X → ℝ} (hf : Continuous f.uncurry)
    {g : ℝ → ℝ} (hg : ∀ u v, |g u - g v| ≤ |u - v|)
    (hi : ∀ l q, Integrable (fun ω => g (∑ a ∈ s l ω, f q (x l ω a))) μ)
    (hc : ∀ l, Integrable (fun ω => ((s l ω).card : ℝ)) μ)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ l, (∫ ω, ((s l ω).card : ℝ) ∂μ) ≤ C)
    {b : ℝ} (hlim : ∀ q, Tendsto (fun l => windowMean μ s x f g l q) atTop (𝓝 b)) :
    TendstoUniformly (windowMean μ s x f g) (fun _ => b) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ := (ε / 2) / C
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t, ht⟩ := compact_kernel_net hk hf hδ
  have hfin : ∀ᶠ l in atTop, ∀ q ∈ (t : Set Q), dist (windowMean μ s x f g l q) b < ε / 2 :=
    (eventually_all_finite t.finite_toSet).mpr fun q _ =>
      Metric.tendsto_nhds.mp (hlim q) _ (half_pos hε)
  filter_upwards [hfin] with l hl
  intro q
  obtain ⟨r, hr, hqr⟩ := ht q
  have diff : dist (windowMean μ s x f g l q) (windowMean μ s x f g l r) ≤ ε / 2 := by
    rw [dist_eq_norm, windowMean, windowMean, ← integral_sub (hi l q) (hi l r)]
    have hmajor : (∫ ω, ((s l ω).card : ℝ) * δ ∂μ) ≤ ε / 2 := by
      rw [integral_mul_const]
      calc
        _ ≤ C * δ := mul_le_mul_of_nonneg_right (hbound l) hδ.le
        _ = ε / 2 := mul_div_cancel₀ _ hC.ne'
    apply le_trans _ hmajor
    apply norm_integral_le_of_norm_le ((hc l).mul_const δ)
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    apply (hg _ _).trans
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ s l ω, δ := Finset.sum_le_sum fun a ha => (hqr _ (hx l ω a ha)).le
      _ = ((s l ω).card : ℝ) * δ := by simp
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_triangle _ (windowMean μ s x f g l r) _)
    (by linarith [hl r hr])

#print axioms compact_kernel_net
#print axioms laplace_contraction
#print axioms windowMean
#print axioms uniform_window_limit

end Paper2.Period
