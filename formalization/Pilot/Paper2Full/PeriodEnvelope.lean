import Pilot.Paper2Full.PeriodCount
import Pilot.Paper2Full.PeriodCover
import Pilot.Paper2Full.PeriodBound

/-!
# A uniform second moment envelope for observations at the seams

The counts used to dominate the array are full-window counts in translated
copies of the uncut process. Each has the original second moment bound. No
independence among the dominating counts is required.
-/

open MeasureTheory Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000

variable {d k Ω : Type} [Fintype d] [DecidableEq d] [Fintype k] {K : ℕ}

omit [DecidableEq d] in
theorem transformed_bound {r A C : ℝ} (X : Set (d → ℝ)) (hfin : (X ∩ window d r).Finite)
    (hk : Fintype.card k ≤ 2) {f : (k → d → ℝ) → ℝ}
    (hs : ∀ y, f y ≠ 0 → ∀ i, y i ∈ window d r) (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C)
    (g : ℝ → ℝ) (hg : ∀ t, (∀ y, 0 ≤ f y) → 0 ≤ t → |g t| ≤ A + |t|)
    (hg' : (¬ ∀ y, 0 ≤ f y) → ∀ t, |g t| ≤ A + |t|)
    {N : ℝ} (hN : (hfin.toFinset.card : ℝ) ≤ N) :
    |g (observable f X)| ≤ A + C + C * N ^ 2 := by
  classical
  have hgt : |g (observable f X)| ≤ A + |observable f X| := by
    by_cases h : ∀ y, 0 ≤ f y
    · refine hg _ h ?_
      unfold observable
      apply tsum_nonneg
      intro y
      split_ifs
      · exact h y
      · exact le_rfl
    · exact hg' h _
  have hpow : (hfin.toFinset.card : ℝ) ^ Fintype.card k ≤ 1 + N ^ 2 := by
    by_cases hc : hfin.toFinset.card = 0
    · by_cases hk0 : Fintype.card k = 0
      · rw [hk0, pow_zero]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [hc, Nat.cast_zero, zero_pow hk0]
        positivity
    · have hu : (1 : ℝ) ≤ hfin.toFinset.card := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
      exact (pow_le_pow_right₀ hu hk).trans ((pow_le_pow_left₀ (by positivity) hN 2).trans
        (le_add_of_nonneg_left zero_le_one))
  linarith [observable_bound hfin hs hC hf, mul_le_mul_of_nonneg_right hpow hC]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The actual local particle count, not a random bound supplied separately. -/
def massAt (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (r : ℝ) (x : Ω) : ℝ := ((hx x _ (compact_window r)).toFinset.card : ℝ)

/-- Uniform second-moment domination at every phase, regardless of the number
of cells, their side length, or the assignment of independent samples. -/
theorem boundary_counts (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    {a r : ℝ} (ha : 0 < a) (hr : 2*r < a) (hK : 0 < K)
    (hm : Measurable (massAt X hx r)) (hi : Integrable (fun x => massAt X hx r x ^ 2) μ)
    (idx : (d → Fin K) → ℕ) :
    ∃ N : (d → ℝ) → Neighbors d → (ℕ → Ω) → ℝ,
      (∀ t, Measurable (fun p : (d → ℝ) × (ℕ → Ω) => N p.1 t p.2)) ∧
      (∀ u t, Integrable (fun w => N u t w ^ 2) (Measure.infinitePi (fun _ : ℕ => μ)) ∧
        (∫ w, N u t w ^ 2 ∂Measure.infinitePi (fun _ : ℕ => μ)) ≤ ∫ x, massAt X hx r x ^ 2 ∂μ) ∧
      ∀ u (w : ℕ → Ω),
        let V := arrayMatrix (fun b => sampleCell a (X (w (idx b))) (hx (w (idx b)))) a
        ∃ hfin : (Set.range (point V u) ∩ window d r).Finite,
          (hfin.toFinset.card : ℝ) ≤ ∑ t, N u t w := by
  classical
  obtain ⟨c,hcov⟩ := cover_array (d := d) ha hr hK
  let v := fun (u : d → ℝ) t i => phaseOrigin a K u i - a * (phaseBox a r K u t i : ℝ)
  let j := fun u t => idx (c (phaseBox a r K u t))
  let N := fun u (t : Neighbors d) (w : ℕ → Ω) => massAt X hx r (T (v u t) (w (j u t)))
  refine ⟨N, ?_, ?_, ?_⟩
  · intro t
    have hv : Continuous (phaseOrigin (d := d) a K) := by unfold phaseOrigin; fun_prop
    have had : Measurable (fun u => phaseBox a r K u t) := by
      unfold phaseBox
      exact (measurable_address a r (bits d t)).comp hv.measurable
    have hj : Measurable (fun u => j u t) :=
      (measurable_of_countable (fun z => idx (c z))).comp had
    have hvt : Measurable (fun u => v u t) := by
      apply measurable_pi_lambda
      intro i
      exact ((measurable_pi_apply i).comp hv.measurable).sub (measurable_const.mul
        ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((measurable_pi_apply i).comp had)))
    have heval : Measurable (fun p : (d → ℝ) × (ℕ → Ω) => p.2 (j p.1 t)) :=
      measurable_lookup _ hj
    exact hm.comp (hmeas.comp ((hvt.comp measurable_fst).prodMk heval))
  · intro u t
    have hj : Measurable (fun w : ℕ → Ω => w (j u t)) := measurable_pi_apply _
    have hn : Measurable (N u t) := hm.comp ((hp (v u t)).measurable.comp hj)
    exact sample_second (T (v u t)) (hp (v u t)) (massAt X hx r) hm hi (j u t) (N u t) hn
      (Filter.Eventually.of_forall (fun w => le_rfl))
  · intro u w V
    let Z := fun t => X (T (v u t) (w (j u t)))
    have hz (t : Neighbors d) : (Z t ∩ window d r).Finite := hx _ _ (compact_window r)
    have hcover : ∀ y ∈ window d r, y ∈ Set.range (point V u) → ∃ t, y ∈ Z t := by
      intro y hy hy'
      obtain ⟨t,h⟩ := hcov u (fun b => X (w (idx b))) (fun b => hx (w (idx b))) y hy hy'
      exact ⟨t,(ht _ _ _).mpr h⟩
    obtain ⟨hfin,hle⟩ := visible_count _ r Z hz hcover
    refine ⟨hfin, ?_⟩
    have he : (hfin.toFinset.card : ℝ) ≤ ((∑ t, (hz t).toFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [Nat.cast_sum] at he
    exact he

#print axioms transformed_bound
#print axioms massAt
#print axioms boundary_counts

end Paper2.Period
