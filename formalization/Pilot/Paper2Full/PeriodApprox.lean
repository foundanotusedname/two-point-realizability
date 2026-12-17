import Pilot.Paper2Full.PeriodInterior
import Pilot.Paper2Full.PeriodTolerance
import Pilot.Paper2Full.PeriodBorder

/-!
# Deterministic approximation of finite families by genuine period matrices

The array in this statement is the actual restriction of independent draws,
repeated periodically. The target action need not be ergodic.
-/

open MeasureTheory Filter Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3000000

variable {d Ω ι : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ι → ℕ}

omit [MeasurableSpace Ω] in
theorem split_draws (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, Continuous (g i)) (hs : ∀ i y, f i y ≠ 0 → ∀ j, y j ∈ window d r)
    (K : ℕ) (w : ℕ → Ω) (i : ι) :
    average (f i) (g i) (sampled X hx a (K+1) w) =
      (∑ j ∈ Finset.range (Fintype.card (Cells d K)), ∫ u in safe d (2*r/a),
        g i (observable (f i) (X (T (a • u) (w j)))) ∂volume) /
          (Fintype.card (Cells d K) : ℝ) + borderError X hx f g a r (K+1) w i := by
  have he (u : d → ℝ) (j : ℕ) : X (T (a • u) (w j)) =
      {y | (fun i => a * u i + y i) ∈ X (w j)} := Set.ext fun y => ht _ _ y
  simp only [he]
  rw [← draw_sum (κ := Cells d K)]
  exact split_sample (fun b => X (w (draw b))) (fun b => hx (w (draw b))) ha hr
    (Nat.succ_pos K) (hf i) (hfc i) (hs i) (hg i)

/-- Arbitrarily large arrays can be chosen for every sufficiently large
box length. The side length and the number of boxes are selected in this
order. No ergodicity or higher moment assumption is involved. -/
theorem approximate_arrays [Fintype ι] [Nonempty d] (X : Ω → Set (d → ℝ))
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
    (hobs : ∀ i, Measurable (fun x => g i (observable (f i) (X x)))) :
    ∀ᶠ a : ℝ in atTop, 4*r < a ∧ ∀ᶠ K : ℕ in atTop, ∃ w : ℕ → Ω, ∀ i,
      |average (f i) (g i) (sampled X hx a (K+1) w) -
        ∫ x, g i (observable (f i) (X x)) ∂μ| < 2 * ε := by
  classical
  let H := fun i x => g i (observable (f i) (X x))
  let D := A + C + C * ((2 ^ Fintype.card d : ℕ) : ℝ)^2 * (∫ x, massAt X hx r x ^ 2 ∂μ)
  have hHi (i : ι) : Integrable (H i) μ := by
    apply ((integrable_const (A + C)).add (hi.const_mul C)).mono' (hobs i).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact transformed_bound _ (hx x _ (compact_window r)) (by simpa using hn i)
      (hs i) hC (hfC i) (g i) (hgA i) (hgA' i) le_rfl
  filter_upwards [small_strips d hr.le hε D (fun _ : Unit => 0),
    small_strips d hr.le hε D (fun i => ∫ x, H i x ∂μ)] with a hsmall hbias
  have ha := hsmall.1
  have ha0 : 0 < a := by linarith
  let ν := volume.restrict (safe d (2*r/a))
  let σ := volume.restrict (Icc (0 : d → ℝ) 1 \ safe d (2*r/a))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (ne_of_lt isCompact_Icc.measure_lt_top)
  have he : σ.real Set.univ * D ≤ ε / 2 := by simpa [σ] using hsmall.2.1
  have hb (K : ℕ) := border_bound X hx T hp hmeas ht ha0 (show 2*r < a by linarith)
    (Nat.succ_pos K) hm hi f g hn hf hfc hg hs hA hC hfC hgA hgA'
  choose B hBi hBn hBe hBd using hb
  let R := fun (u : d → ℝ) => T (a • u)
  have hR : Measurable R.uncurry :=
    hmeas.comp ((measurable_const.smul measurable_fst).prodMk measurable_snd)
  have hsel := stationary_selection (ν := ν) R hR (fun u => hp (a • u)) H hobs hHi
    (fun K => Fintype.card (Cells d K)) (cells_grow d)
    B hBi (fun K => Eventually.of_forall (hBn K)) hε
    (Eventually.of_forall fun K => (hBe K).trans he) hbias.2.2
    (fun K => borderError X hx f g a r (K+1)) hBd
    (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  refine ⟨ha, ?_⟩
  filter_upwards [hsel] with K hK
  obtain ⟨w,_,hw⟩ := hK
  refine ⟨w, fun i => ?_⟩
  rw [split_draws X hx T ht ha0 hr f g hf hfc hg hs K w i]
  exact hw i

#print axioms split_draws
#print axioms approximate_arrays

end Paper2.Period
