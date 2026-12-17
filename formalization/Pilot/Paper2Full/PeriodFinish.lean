import Pilot.Paper2Full.PeriodApprox
import Pilot.Paper2Full.PeriodRelabel

/-!
# Generic empirical templates for stationary point sets

The finite family may mix first and second factorial tests with Laplace
tests. One unit-mass first test of positive expectation guarantees at least
three motif columns. The empirical matrix is constructed inside the proof.
-/

open MeasureTheory Filter Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3000000

variable {d Ω ι : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ι → ℕ}

theorem finite_generic_templates [Fintype ι] [Nonempty d] (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    {r A C ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hm : Measurable (massAt X hx r)) (hi : Integrable (fun x => massAt X hx r x ^ 2) μ)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (hn : ∀ i, n i ≤ 2) (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, Continuous (g i)) (hs : ∀ i y, f i y ≠ 0 → ∀ j, y j ∈ window d r)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hfC : ∀ i y, |f i y| ≤ C)
    (hgA : ∀ i t, (∀ y, 0 ≤ f i y) → 0 ≤ t → |g i t| ≤ A + |t|)
    (hgA' : ∀ i, (¬ ∀ y, 0 ≤ f i y) → ∀ t, |g i t| ≤ A + |t|)
    (hobs : ∀ i, Measurable (fun x => g i (observable (f i) (X x))))
    (i : ι) (j : Fin (n i)) (he : n i = 1)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hφs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) (hφ : ∀ y, f i y = φ (y j)) (hid : g i = id)
    (hpos : 0 < ∫ x, g i (observable (f i) (X x)) ∂μ) :
    ∃ m : ℕ, 3 ≤ m ∧ ∃ W : Matrix d (d ⊕ Fin m) ℝ,
      generic W ∧ IsUnit (basis W).det ∧ ∀ l,
        |average (f l) (g l) W - ∫ x, g l (observable (f l) (X x)) ∂μ| < ε := by
  classical
  let b (l : ι) := ∫ x, g l (observable (f l) (X x)) ∂μ
  let δ := min ε (b i / 2)
  have hb : 0 < b i := hpos
  have hd : 0 < δ := lt_min hε (by positivity)
  have hdb : 0 < b i - δ := by linarith [show δ ≤ b i / 2 from min_le_right _ _]
  have hsample := approximate_arrays X hx T hp hmeas ht hr (half_pos hd)
    hm hi f g hn hf hfc hg hs hA hC hfC hgA hgA' hobs
  obtain ⟨a,⟨ha,hK⟩,ha1,hvol⟩ := (hsample.and ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_gt_atTop (2 / (b i - δ))))).exists
  obtain ⟨K,w,hw⟩ := hK.exists
  let V := sampled X hx a (K+1) w
  have hv : IsUnit (basis V).det := array_nonsingular _ (by linarith : 0 < a) (Nat.succ_pos K)
  have hclose (l : ι) : |average (f l) (g l) V - b l| < δ := by
    simpa only [two_mul, add_halves] using hw l
  have hlarge : 2 < (b i - δ) * |(basis V).det| := by
    have hKa : a ≤ a * ((K+1 : ℕ) : ℝ) := by
      have hk : (1 : ℝ) ≤ ((K+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
      exact le_mul_of_one_le_right (by linarith) hk
    have hp : a * ((K+1 : ℕ) : ℝ) ≤ (a * ((K+1 : ℕ) : ℝ)) ^ Fintype.card d := by
      simpa only [pow_one] using pow_le_pow_right₀ (ha1.trans hKa)
        (show 1 ≤ Fintype.card d from Fintype.card_pos)
    unfold V sampled
    rw [array_det, mul_comm (b i - δ)]
    exact ((div_lt_iff₀ hdb).mp hvol).trans_le
      (mul_le_mul_of_nonneg_right ((hKa.trans hp).trans (le_abs_self _)) hdb.le)
  obtain ⟨m,hm',W,hwg,hdet,hgood⟩ := generic_sample hv f g hf hfc hg b hclose
    i j he hc hφs hu hφ hid hlarge
  exact ⟨m,hm',W,hwg,hdet,fun l => (hgood l).trans_le (min_le_left _ _)⟩

/-- The transforms used for the first and second factorial moments and for
Laplace tests meet the growth conditions in the preceding theorem. -/
theorem usual_transform {Y : Type} (f : Y → ℝ) (g : ℝ → ℝ)
    (h : g = id ∨ ((∀ y, 0 ≤ f y) ∧ g = fun t => Real.exp (-t))) :
    Continuous g ∧ (∀ t, (∀ y, 0 ≤ f y) → 0 ≤ t → |g t| ≤ 1 + |t|) ∧
      ((¬ ∀ y, 0 ≤ f y) → ∀ t, |g t| ≤ 1 + |t|) := by
  rcases h with rfl | ⟨hf,rfl⟩
  · exact ⟨continuous_id,fun t _ _ => le_add_of_nonneg_left zero_le_one,
      fun _ _ => le_add_of_nonneg_left zero_le_one⟩
  · refine ⟨by fun_prop, ?_, fun h => (h hf).elim⟩
    intro t _ ht
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)).trans (le_add_of_nonneg_right (abs_nonneg _))

#print axioms finite_generic_templates
#print axioms usual_transform

end Paper2.Period
