import Pilot.Paper2Full.PeriodDomination
import Pilot.Paper2Full.PeriodIndex
import Pilot.Paper2Full.PeriodEnvelope
import Pilot.Paper2Full.PeriodSplit

/-!
# The actual boundary average of the sampled period matrix

The number of motif columns depends on the sample. The preceding envelope
lemmas let us estimate the boundary contribution of this matrix directly
without choosing any measurable ordering of its particles.
-/

open MeasureTheory Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2200000

variable {d Ω ι : Type} [Fintype d] [DecidableEq d] {K : ℕ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def sampled (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (a : ℝ) (K : ℕ) (w : ℕ → Ω) :=
  arrayMatrix (fun b : d → Fin K => sampleCell a (X (w (draw b))) (hx (w (draw b)))) a

omit [MeasurableSpace Ω] in
theorem sampled_injective (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    {a : ℝ} (ha : 0 < a) (hK : 0 < K) (w : ℕ → Ω) (u : d → ℝ) :
    Function.Injective (point (sampled X hx a K w) u) := by
  apply injective_at_phase
  apply array_injective _ ha hK
  intro c y hy
  exact ((finite_tile_sample a (X (w (draw c))) (hx (w (draw c)))).mem_toFinset.mp hy).2

def borderError {n : ι → ℕ} (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (a r : ℝ) (K : ℕ) (w : ℕ → Ω) (i : ι) :=
  (∑ c : d → Fin K, ∫ u in Icc (0 : d → ℝ) 1 \ safe d (2*r/a),
    g i (factorial (f i) (sampled X hx a K w) (centerPhase c u)) ∂volume) /
      (Fintype.card (d → Fin K) : ℝ)

/-- One random variable dominates the absolute boundary average for every
member of the test family. Its expected value tends to zero with the strip
volume, uniformly in the number of cells. -/
theorem border_bound {n : ι → ℕ} (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    {a r A C : ℝ} (ha : 0 < a) (hr : 2*r < a) (hK : 0 < K)
    (hm : Measurable (massAt X hx r)) (hi : Integrable (fun x => massAt X hx r x ^ 2) μ)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (hn : ∀ i, n i ≤ 2) (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, Continuous (g i)) (hs : ∀ i y, f i y ≠ 0 → ∀ j, y j ∈ window d r)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hfC : ∀ i y, |f i y| ≤ C)
    (hgA : ∀ i t, (∀ y, 0 ≤ f i y) → 0 ≤ t → |g i t| ≤ A + |t|)
    (hgA' : ∀ i, (¬ ∀ y, 0 ≤ f i y) → ∀ t, |g i t| ≤ A + |t|) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let σ := volume.restrict (Icc (0 : d → ℝ) 1 \ safe d (2*r/a))
    ∃ B : (ℕ → Ω) → ℝ, Integrable B P ∧ (∀ w, 0 ≤ B w) ∧
      (∫ w, B w ∂P) ≤ σ.real Set.univ *
        (A + C + C * ((2 ^ Fintype.card d : ℕ) : ℝ)^2 * (∫ x, massAt X hx r x ^ 2 ∂μ)) ∧
      ∀ᵐ w ∂P, ∀ i, |borderError X hx f g a r K w i| ≤ B w := by
  classical
  intro P σ
  letI : NeZero K := ⟨hK.ne'⟩
  haveI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (ne_of_lt
    ((measure_mono diff_subset).trans_lt isCompact_Icc.measure_lt_top))
  let F := fun (c : d → Fin K) (w : ℕ → Ω) (i : ι) (u : d → ℝ) =>
    g i (factorial (f i) (sampled X hx a K w) (centerPhase c u))
  let E := fun c w i => ∫ u, F c w i u ∂σ
  obtain ⟨N,hNm,hNi,hNc⟩ := boundary_counts X hx T hp hmeas ht ha hr hK hm hi draw
  unfold borderError
  apply average_envelopes (μ := P) E
  intro c
  have hc : Continuous (centerPhase c) := by unfold centerPhase; fun_prop
  let L := fun u => N (centerPhase c u)
  have hL (t : Neighbors d) : Measurable (fun p : (d → ℝ) × (ℕ → Ω) => L p.1 t p.2) :=
    (hNm t).comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨B,hBi,hBn,hBe,hB⟩ := envelope_bound (ν := σ) (μ := P) L
    (add_nonneg hA hC) hC hL (fun u t => (hNi (centerPhase c u) t).1)
      (fun u t => (hNi (centerPhase c u) t).2)
  refine ⟨B,hBi,hBn,hBe,?_⟩
  filter_upwards [hB] with w hw
  intro i
  apply hw (F c w i)
  · have hv : IsUnit (basis (sampled X hx a K w)).det := array_nonsingular _ ha hK
    exact (center_integrable hK c hv (hf i) (hfc i) (hg i)).mono_set diff_subset
  · intro u
    obtain ⟨hfin,hle⟩ := hNc (centerPhase c u) w
    unfold F
    rw [factorial_observable _ _ _ (sampled_injective X hx ha hK w _)]
    exact transformed_bound _ hfin (by simpa using hn i) (hs i) hC (hfC i) (g i)
      (hgA i) (hgA' i) hle

#print axioms sampled
#print axioms sampled_injective
#print axioms borderError
#print axioms border_bound

end Paper2.Period
