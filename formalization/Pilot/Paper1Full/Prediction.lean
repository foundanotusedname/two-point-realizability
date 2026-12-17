import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
Paper 1, Section 2. Local binary prediction, spatial stopping certificates and
the d-th moment, the adjacent-volume obstruction, and the count variance bound.
We use a decreasing geometric position constraint via the radius-indexed
local input sigma fields; the sigma fields can be arbitrary in the proofs.
-/

open MeasureTheory Finset Filter
noncomputable section
namespace Paper1Full.Prediction

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Bayes risk on the local sigma field, without requiring existence of a minimizer. -/
def risk (X : Ω → Bool) (localInput : MeasurableSpace Ω) : ℝ :=
  sInf {p : ℝ | ∃ Y : Ω → Bool, Measurable[localInput] Y ∧ p = μ.real {ω | X ω ≠ Y ω}}

theorem risk_nonneg (X : Ω → Bool) (L : ℕ → MeasurableSpace Ω) (r : ℕ) : 0 ≤ risk μ X (L r) := by
  refine le_csInf ⟨_, fun _ => true, measurable_const, rfl⟩ ?_
  rintro p ⟨Y,hY,rfl⟩
  exact measureReal_nonneg

theorem risk_le (X : Ω → Bool) (L : ℕ → MeasurableSpace Ω) (r : ℕ) {Y : Ω → Bool}
    (hY : Measurable[L r] Y) :
    risk μ X (L r) ≤ μ.real {ω | X ω ≠ Y ω} := by
  refine csInf_le ?_ ⟨Y, hY, rfl⟩
  refine ⟨0, ?_⟩
  rintro p ⟨Z,_,rfl⟩
  exact measureReal_nonneg

theorem risk_antitone (X : Ω → Bool) (L : ℕ → MeasurableSpace Ω) (hL : Monotone L) :
    Antitone (fun r => risk μ X (L r)) := by
  intro a b hab
  refine le_csInf ⟨_, fun _ => false, measurable_const, rfl⟩ ?_
  rintro p ⟨Y,hY,rfl⟩
  exact risk_le μ X L b (hY.mono (hL hab) le_rfl)

variable [IsProbabilityMeasure μ]

/-- A local decoder reads a certified value whenever the radius is short enough. -/
theorem risk_tail (X : Ω → Bool) (R : Ω → ℕ) (L : ℕ → MeasurableSpace Ω) (r : ℕ)
    (cert : ∃ Y : Ω → Bool, Measurable[L r] Y ∧ ∀ᵐ ω ∂μ, R ω ≤ r → X ω = Y ω) :
    risk μ X (L r) ≤ μ.real {ω | r < R ω} := by
  obtain ⟨Y,hY,hc⟩ := cert
  refine (risk_le μ X L r hY).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [hc] with ω hω h
  exact lt_of_not_ge (fun hn => h (hω hn))

/-- Pathwise tail summation bounded by the exact integer power. -/
theorem truncated_tail (m d : ℕ) (hd : 1 ≤ d) (s : Finset ℕ) :
    (∑ r ∈ s, if r < m then (r:ℝ)^(d-1) else 0) ≤ (m:ℝ)^d := by
  rw [← sum_filter]
  have hp : (s.filter (· < m)).card ≤ m := by
    conv_rhs => rw [← card_range m]
    exact card_le_card (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  calc
    _ ≤ ∑ _r ∈ s.filter (· < m), (m:ℝ)^(d-1) := by
      refine sum_le_sum fun r hr => pow_le_pow_left₀ (by positivity) ?_ _
      exact_mod_cast (mem_filter.mp hr).2.le
    _ ≤ (m:ℝ) * (m:ℝ)^(d-1) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hd]

theorem moment_controls_prediction (d : ℕ) (hd : 1 ≤ d) (X : Ω → Bool) (R : Ω → ℕ)
    (hR : Measurable R) (L : ℕ → MeasurableSpace Ω)
    (cert : ∀ r, ∃ Y : Ω → Bool, Measurable[L r] Y ∧ ∀ᵐ ω ∂μ, R ω ≤ r → X ω = Y ω)
    (hint : Integrable (fun ω => (R ω : ℝ)^d) μ) (s : Finset ℕ) :
    (∑ r ∈ s, (r:ℝ)^(d-1) * risk μ X (L r)) ≤ ∫ ω, (R ω : ℝ)^d ∂μ := by
  let g (r : ℕ) := {ω | r < R ω}.indicator (fun _ => (r:ℝ)^(d-1))
  have hs (r : ℕ) : MeasurableSet {ω | r < R ω} :=
    measurableSet_lt measurable_const hR
  have hg (r : ℕ) (_hr : r ∈ s) : Integrable (g r) μ :=
    (integrable_const _).indicator (hs r)
  calc
    _ ≤ ∑ r ∈ s, ∫ ω, g r ω ∂μ := by
      refine sum_le_sum fun r _ => ?_
      unfold g
      rw [integral_indicator (hs r), setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (risk_tail μ X R L r (cert r)) (by positivity)
    _ ≤ _ := by
      rw [← integral_finset_sum s hg]
      apply integral_mono (integrable_finset_sum s hg) hint
      intro ω
      refine le_trans (le_of_eq ?_) (truncated_tail (R ω) d hd s)
      exact sum_congr rfl fun r _ => by by_cases h : r < R ω <;> simp [g, h]

theorem infinite_coding_moment (d : ℕ) (hd : 1 ≤ d) (X : Ω → Bool) (R : Ω → ℕ)
    (hR : Measurable R) (L : ℕ → MeasurableSpace Ω)
    (cert : ∀ r, ∃ Y : Ω → Bool, Measurable[L r] Y ∧ ∀ᵐ ω ∂μ, R ω ≤ r → X ω = Y ω)
    (hdiv : ¬ Summable (fun r : ℕ => (r:ℝ)^(d-1) * risk μ X (L r))) :
    (∫⁻ ω, ENNReal.ofReal ((R ω:ℝ)^d) ∂μ) = ⊤ := by
  by_contra ne
  have hint : Integrable (fun ω => (R ω:ℝ)^d) μ := by
    refine ⟨(show Measurable (fun ω => (R ω:ℝ)^d) by fun_prop).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by filter_upwards with ω; positivity)]
    exact lt_top_iff_ne_top.mpr ne
  apply hdiv
  exact summable_of_sum_le (fun r => mul_nonneg (by positivity) (risk_nonneg μ X L r))
    (fun n => moment_controls_prediction μ d hd X R hR L cert hint n)

def alpha (φ : ℝ) := min φ (1-φ)

/-- Mixed differences, in recursive form. The individual sides can differ. -/
theorem adjacent_volumes (φ : ℝ)
    (d : ℕ) (a : ℕ → ℕ) :
    ∃ n : ℕ → ℕ, (∀ i, n i = a i ∨ n i = a i + 1) ∧
      ∀ k : ℤ, alpha φ / 2^d ≤ |φ * (∏ i ∈ range d, (n i:ℝ)) - k| := by
  induction d with
  | zero =>
    refine ⟨a, fun _ => Or.inl rfl, fun k => ?_⟩
    simp only [pow_zero, div_one, range_zero, prod_empty, mul_one]
    rcases le_or_gt k 0 with h | h
    · have hk : (k:ℝ) ≤ 0 := by exact_mod_cast h
      exact (min_le_left _ _).trans (by linarith [le_abs_self (φ - k)])
    · have hk : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      exact (min_le_right _ _).trans (by linarith [neg_le_abs (φ - k)])
  | succ d ih =>
    obtain ⟨n,hn,hgap⟩ := ih
    let m := fun b : ℕ => Function.update n d (a d + b)
    have hm (b : ℕ) (hb : b = 0 ∨ b = 1) : ∀ i, m b i = a i ∨ m b i = a i + 1 := by
      intro i
      by_cases hi : i = d
      · subst i; rcases hb with rfl | rfl <;> simp [m]
      · simpa [m,hi] using hn i
    let x := φ * (∏ i ∈ range d, (n i:ℝ))
    have he (b : ℕ) : φ * (∏ i ∈ range (d+1), (m b i:ℝ)) = x * ((a d:ℝ) + b) := by
      rw [prod_range_succ]
      have eq : (∏ i ∈ range d, (m b i:ℝ)) = ∏ i ∈ range d, (n i:ℝ) := by
        exact prod_congr rfl fun i hi => by simp [m, (mem_range.mp hi).ne]
      rw [eq]
      simp [m,x,mul_assoc]
    by_contra! h
    obtain ⟨k,hk⟩ := h (m 0) (hm 0 (Or.inl rfl))
    obtain ⟨l,hl⟩ := h (m 1) (hm 1 (Or.inr rfl))
    rw [he, Nat.cast_zero, add_zero,pow_succ,← div_div] at hk
    rw [he, Nat.cast_one,pow_succ,← div_div] at hl
    have g : alpha φ / 2^d ≤ |x - ((l-k:ℤ) : ℝ)| := hgap (l-k)
    rw [Int.cast_sub] at g
    rcases abs_cases (x - ((l:ℝ) - k)) with ha|ha <;>
      linarith [(abs_lt.mp hl).1,(abs_lt.mp hl).2,(abs_lt.mp hk).1,(abs_lt.mp hk).2]

theorem count_variance (D : Ω → ℤ) (a : ℝ) (hi : Integrable (fun ω => (D ω:ℝ)) μ)
    (hs : Integrable (fun ω => ((D ω:ℝ)-a)^2) μ) (he : (∫ ω, (D ω:ℝ) ∂μ) = a) :
    Int.fract a * (1-Int.fract a) ≤ ∫ ω, ((D ω:ℝ)-a)^2 ∂μ := by
  let f := Int.fract a
  let g := fun ω => ((D ω:ℝ) - a)*(1-2*f) + f*(1-f)
  have hg : Integrable g μ :=
    ((hi.sub (integrable_const a)).mul_const _).add (integrable_const _)
  have eg : (∫ ω, g ω ∂μ) = f*(1-f) := by
    unfold g
    have hsub : Integrable (fun ω => ((D ω:ℝ)-a)*(1-2*f)) μ := (hi.sub (integrable_const a)).mul_const _
    rw [integral_add hsub (integrable_const _),
      integral_mul_const, integral_sub hi (integrable_const _), he]
    simp
  apply eg.ge.trans
  apply integral_mono hg hs
  intro ω
  have hp : 0 ≤ ((D ω:ℝ) - ⌊a⌋)*((D ω:ℝ) - ⌊a⌋ - 1) := by
    rcases le_or_gt (D ω) ⌊a⌋ with k|k
    · have t : (D ω:ℝ) ≤ ⌊a⌋ := by exact_mod_cast k
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have t : (⌊a⌋:ℝ) + 1 ≤ (D ω:ℝ) := by
        exact_mod_cast (show ⌊a⌋ + 1 ≤ D ω by omega)
      exact mul_nonneg (by linarith) (by linarith)
  change ((D ω:ℝ) - a)*(1-2*f) + f*(1-f) ≤ ((D ω:ℝ)-a)^2
  unfold f Int.fract
  linarith

/-- The torus argument for any collection of integer counts with the exact
first and centered second moments of a block factor periodization. -/
theorem block_lower (φ χ : ℝ) (hφ : 0 < φ) (hφ' : φ < 1)
    (r d : ℕ)
    (hcounts : ∀ n : ℕ → ℕ, (∀ i, n i = 4*r+1 ∨ n i = 4*r+1+1) →
      let V := ∏ i ∈ range d, (n i:ℝ)
      ∃ D : Ω → ℤ, Integrable (fun ω => (D ω:ℝ)) μ ∧
        Integrable (fun ω => ((D ω:ℝ) - φ*V)^2) μ ∧
        (∫ ω, (D ω:ℝ) ∂μ) = φ*V ∧
        (∫ ω, ((D ω:ℝ)-φ*V)^2 ∂μ) = V*χ) :
    (alpha φ / 2^d) * (1-alpha φ / 2^d) / (4*(r:ℝ)+2)^d ≤ χ := by
  obtain ⟨n,hn,hgap⟩ := adjacent_volumes φ d (fun _ => 4*r+1)
  obtain ⟨D,hi,hs,he,hv⟩ := hcounts n hn
  let V := ∏ i ∈ range d, (n i:ℝ)
  let a := φ*V
  let δ := alpha φ / 2^d
  have hvar := count_variance μ D a hi hs he
  rw [hv] at hvar
  have hp : 0 < V := prod_pos (fun i _ => by
    exact_mod_cast (show 0 < n i by rcases hn i with h|h <;> omega))
  have hvol : V ≤ (4*(r:ℝ)+2)^d := by
    calc
      V ≤ ∏ _i ∈ range d, (4*(r:ℝ)+2) := by
        refine prod_le_prod (fun i _ => by positivity) ?_
        intro i _
        exact_mod_cast (show n i ≤ 4*r+2 by rcases hn i with h|h <;> omega)
      _ = _ := by simp
  have hlo : δ ≤ Int.fract a := by
    have h : δ ≤ |a - ↑⌊a⌋| := hgap ⌊a⌋
    rwa [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))] at h
  have hhi : δ ≤ 1-Int.fract a := by
    have h : δ ≤ |a - ↑(⌊a⌋+1)| := hgap (⌊a⌋+1)
    rw [Int.cast_add, Int.cast_one,abs_of_nonpos (by linarith [Int.lt_floor_add_one a])] at h
    unfold Int.fract
    linarith
  have hlow : δ*(1-δ) ≤ V*χ :=
    le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]) hvar
  have hd : 0 < δ := div_pos (lt_min hφ (sub_pos.mpr hφ')) (by positivity)
  have hχ : 0 ≤ χ := nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg hd.le (by linarith)) hlow) hp
  rw [div_le_iff₀ (by positivity), mul_comm χ]
  exact hlow.trans (mul_le_mul_of_nonneg_right hvol hχ)

/-- Discretization step for the prediction proof. Two independent copies
are integrated in separate variables. -/
theorem independent_copy_gap (x δ : ℝ) (hgap : ∀ k : ℤ, δ ≤ |x - k|)
    (D : Ω → ℤ) (hi : Integrable (fun ω => (D ω:ℝ)) μ)
    (hh : Integrable (fun ω => ∫ w, |(D w:ℝ) - D ω| ∂μ) μ) :
    δ ≤ |x - ∫ ω, (D ω:ℝ) ∂μ| + ∫ ω, ∫ w, |(D w:ℝ) - D ω| ∂μ ∂μ := by
  let y := ∫ ω, (D ω:ℝ) ∂μ
  have h (ω : Ω) : δ - |x - y| ≤ ∫ w, |(D w:ℝ) - D ω| ∂μ := by
    have hd := hgap (D ω)
    have ht := abs_sub_le x y (D ω : ℝ)
    have hb := norm_integral_le_integral_norm (μ := μ) (fun w => (D w:ℝ) - D ω)
    rw [integral_sub hi (integrable_const _), integral_const, show μ.real Set.univ = 1 by simp, one_smul] at hb
    simp only [Real.norm_eq_abs] at hb
    exact le_trans (by linarith : δ - |x-y| ≤ |y - D ω|) hb
  have ht := integral_mono (integrable_const _) hh h
  rw [integral_const, show μ.real Set.univ = 1 by simp, one_smul] at ht
  change δ ≤ |x - y| + _
  linarith

def massTerm (d : ℕ) (τ : ℕ → ℝ) (r : ℕ) := (r:ℝ)^(d-1) * τ r
def remainder (d : ℕ) (τ : ℕ → ℝ) (n : ℕ) :=
  (∑' r, massTerm d τ r) - ∑ r ∈ range n, massTerm d τ r

theorem doubled_decay {τ : ℕ → ℝ} (hτ : Antitone τ) (ht : ∀ r, 0 ≤ τ r)
    {d : ℕ} (hd : 1 ≤ d) (hs : Summable (massTerm d τ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^d * τ (n+n)) atTop (nhds 0) := by
  have h := hs.hasSum.tendsto_sum_nat
  have hn : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hdiff := (h.comp hn).sub h
  rw [sub_self] at hdiff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun n => mul_nonneg (by positivity) (ht _)) ?_
  intro n
  change _ ≤ (∑ r ∈ range (n+n), massTerm d τ r) - ∑ r ∈ range n, massTerm d τ r
  rw [sum_range_add,add_sub_cancel_left]
  calc
    _ = ∑ _r ∈ range n, (n:ℝ)^(d-1) * τ (n+n) := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← pow_succ',Nat.sub_add_cancel hd]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      exact mul_le_mul (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.le_add_right n i) _) (hτ (Nat.add_le_add_left (mem_range.mp hi).le n))
          (ht _) (by positivity)

/-- Quantitative torus transfer. The inputs here are one-block recoupling
costs after adding the 4^d possible changes, and the predictor bias. The
large outer-shell constant accounts for 6(t+1) ≤ 12t, t ≥ 1. -/
theorem prediction_diverges_of_torus (d : ℕ) (hd : 1 ≤ d) (φ : ℝ) (hφ : 0 < φ) (hφ' : φ < 1)
    (X : Ω → Bool) (L : ℕ → MeasurableSpace Ω) (hL : Monotone L)
    (periodize : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ → ℕ, (∀ i, n i = 12*r ∨ n i = 12*r+1) →
      let V := ∏ i ∈ range d, (n i:ℝ)
      let τ := fun i => risk μ X (L i)
      ∃ D : Ω → ℤ, Integrable (fun ω => (D ω:ℝ)) μ ∧
        Integrable (fun ω => ∫ w, |(D w:ℝ) - D ω| ∂μ) μ ∧
        |φ*V - ∫ ω, (D ω:ℝ) ∂μ| ≤ 13^d * ((r:ℝ)^d * τ r) ∧
        ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, r ≤ m ∧
          (∫ ω, ∫ w, |(D w:ℝ) - D ω| ∂μ ∂μ) ≤
          4^d * (2*6^d * ((r:ℝ)^d * τ r) + 4*(d:ℝ)*12^(d-1) *
            ((∑ i ∈ range m, massTerm d τ i) - ∑ i ∈ range r, massTerm d τ i)) + ε) :
    ¬ Summable (massTerm d (fun r => risk μ X (L r))) := by
  intro hs
  let τ := fun r => risk μ X (L r)
  have hn : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have h0 : Tendsto (fun n : ℕ => ((↑(n+n):ℝ)^d * τ (n+n))) atTop (nhds 0) := by
    have ht := (doubled_decay (risk_antitone μ X L hL) (risk_nonneg μ X L) hd hs).const_mul
      ((2:ℝ)^d)
    rw [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => by
      change 2^d * ((n:ℝ)^d * τ (n+n)) = ((↑(n+n):ℝ)^d * τ (n+n))
      rw [Nat.cast_add, ← two_mul (n:ℝ), mul_pow, mul_assoc])
  have h1 : Tendsto (fun n : ℕ => remainder d τ (n+n)) atTop (nhds 0) := by
    have h := hs.hasSum.tendsto_sum_nat
    have hp : Tendsto (fun _ : ℕ => ∑' r, massTerm d τ r) atTop (nhds (∑' r, massTerm d τ r)) := tendsto_const_nhds
    have ht := hp.sub (h.comp hn)
    change Tendsto _ _ (nhds ((∑' r, massTerm d τ r) - ∑' r, massTerm d τ r)) at ht
    rw [sub_self] at ht
    exact ht
  have hx := (h0.const_mul (13^d:ℝ)).add
    (((h0.const_mul (2*6^d:ℝ)).add (h1.const_mul (4*(d:ℝ)*12^(d-1)))).const_mul (4^d:ℝ))
  simp only [mul_zero, add_zero] at hx
  have hpos : 0 < alpha φ / 2^d := div_pos (lt_min hφ (sub_pos.mpr hφ')) (by positivity)
  obtain ⟨j,hj,hu⟩ := ((eventually_ge_atTop 1).and (hx.eventually (gt_mem_nhds hpos))).exists
  obtain ⟨n,hn',hgap⟩ := adjacent_volumes φ d (fun _ => 12*(j+j))
  obtain ⟨D,hi,hh,hbias,hcost⟩ := periodize (j+j) (by omega) n hn'
  have hres : (∫ ω, ∫ w, |(D w:ℝ) - D ω| ∂μ ∂μ) ≤
      4^d * (2*6^d * ((↑(j+j):ℝ)^d * τ (j+j)) + 4*(d:ℝ)*12^(d-1) * remainder d τ (j+j)) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m,_,hm⟩ := hcost ε hε
    apply hm.trans
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub
        (hs.sum_le_tsum (range m) (fun i _ => mul_nonneg (by positivity) (risk_nonneg μ X L i)))
        le_rfl) (by positivity))) (by positivity)) le_rfl
  exact (not_le.mpr hu) ((independent_copy_gap μ _ _ hgap D hi hh).trans (add_le_add hbias hres))

#print axioms independent_copy_gap
#print axioms doubled_decay
#print axioms prediction_diverges_of_torus

#print axioms block_lower
#print axioms risk_nonneg
#print axioms risk_le
#print axioms risk_antitone
#print axioms risk_tail
#print axioms truncated_tail
#print axioms moment_controls_prediction
#print axioms infinite_coding_moment
#print axioms adjacent_volumes
#print axioms count_variance
end Paper1Full.Prediction
