import Pilot.Paper2Full.PeriodScaledLaw

/-!
# The two observation classes after intensity normalization

A first or a second factorial moment uses the identity transform. For
Laplace tests the exponential is evaluated on nonnegative observations.
The probability spaces may change with every selected component.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2000000
variable {d k : Type} [Fintype d] [Fintype k] {Ω : ℕ → Type}
  [∀ n, MeasurableSpace (Ω n)]

theorem scaled_moment_limit (X : ∀ n, Ω n → Set (d → ℝ)) (μ : ∀ n, Measure (Ω n))
    (hx : ∀ n z, ∀ C : Set (d → ℝ), IsCompact C → (X n z ∩ C).Finite)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hi : ∀ n, ∀ h : (k → d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      Integrable (fun z => observable h (X n z)) (μ n))
    (M : ((k → d → ℝ) → ℝ) → ℝ)
    (hm : ∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H →
      Tendsto (fun n => ∫ z, observable H (X n z) ∂μ n) atTop (𝓝 (M H)))
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun n => ∫ z, observable f (dilatedSet (a n) (X n z)) ∂μ n)
      atTop (𝓝 (M f)) := by
  exact dilated_law_limit X μ hx ha hf hs id (fun _ _ => le_rfl) hi
    (fun H hc sc _ => ⟨fun n => hi n H hc sc,M H,hm H hc sc⟩) (hm f hf hs)

theorem scaled_laplace_limit (X : ∀ n, Ω n → Set (d → ℝ)) (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hx : ∀ n z, ∀ C : Set (d → ℝ), IsCompact C → (X n z ∩ C).Finite)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hi : ∀ n, ∀ h : (k → d → ℝ) → ℝ, Continuous h → HasCompactSupport h →
      Integrable (fun z => observable h (X n z)) (μ n))
    (hm : ∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H → (∀ x, 0 ≤ H x) →
      ∃ c : ℝ, Tendsto (fun n => ∫ z, observable H (X n z) ∂μ n) atTop (𝓝 c))
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (hp : ∀ y, 0 ≤ f y)
    {b : ℝ} (hb : Tendsto (fun n => ∫ z, Real.exp (-observable f (X n z)) ∂μ n) atTop (𝓝 b)) :
    Tendsto (fun n => ∫ z, Real.exp (-observable f (dilatedSet (a n) (X n z))) ∂μ n)
      atTop (𝓝 b) := by
  classical
  let G (t : ℝ) := Real.exp (-(max t 0))
  have hc : Continuous G := by unfold G; fun_prop
  have he (Y : Set (d → ℝ)) : G (observable f Y) = Real.exp (-observable f Y) := by
    have hn : 0 ≤ observable f Y := by
      unfold observable
      exact tsum_nonneg fun y => by split_ifs <;> first | exact hp y | exact le_rfl
    unfold G
    rw [max_eq_left hn]
  have hG (n : ℕ) (h : (k → d → ℝ) → ℝ) (hh : Continuous h) (sh : HasCompactSupport h) :
      Integrable (fun z => G (observable h (X n z))) (μ n) := by
    apply (integrable_const (1 : ℝ)).mono'
      (hc.comp_aestronglyMeasurable (hi n h hh sh).aestronglyMeasurable)
    filter_upwards with z
    unfold G
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
  have hlim : Tendsto (fun n => ∫ z, G (observable f (X n z)) ∂μ n) atTop (𝓝 b) := by
    simpa only [he] using hb
  have ht := dilated_law_limit X μ hx ha hf hs G laplace_contraction hG
    (fun H h s p => ⟨fun n => hi n H h s,hm H h s p⟩) hlim
  simpa only [he] using ht

#print axioms scaled_moment_limit
#print axioms scaled_laplace_limit

end Paper2.Period
