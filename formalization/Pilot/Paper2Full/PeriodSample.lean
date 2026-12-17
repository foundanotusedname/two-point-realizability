import Mathlib

/-!
# Simultaneous deterministic selection of a periodic sample

Paper 2, lines 624–641. For each test the complete interior integrals of
independently sampled cells have a first moment. No higher moment of those
integrals is used. Boundary errors can depend on the entire collection of
cells. Clipping the sum of the interior deviations gives a bounded random
variable to which dominated convergence applies.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Finset hiding Icc
open scoped Function
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1200000

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Interior term of the spatial average over `n` sampled cells. -/
def interiorMean (X : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : ι) :=
  (∑ j ∈ range n, X i j ω) / (n : ℝ)

/-- A common realization exists for all the tests. `m K` is the cell count,
which can in particular be the `d`-th power of the number of cells per side.
The boundary term has no independence assumption. -/
theorem select_cells (X : ι → ℕ → Ω → ℝ)
    (hi : ∀ i, Integrable (X i 0) μ)
    (hind : ∀ i, Pairwise ((IndepFun · · μ) on X i))
    (hid : ∀ i j, IdentDistrib (X i j) (X i 0) μ μ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (B : ℕ → Ω → ℝ) (hb : ∀ K, Integrable (B K) μ)
    (hn : ∀ K, 0 ≤ᵐ[μ] B K) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ᶠ K in atTop, (∫ ω, B K ω ∂μ) ≤ ε / 2)
    (good : ℕ → Ω → Prop) (hgood : ∀ K, ∀ᵐ ω ∂μ, good K ω) :
    ∀ᶠ K in atTop, ∃ ω, good K ω ∧ 0 ≤ B K ω ∧ B K ω < ε ∧
      ∀ i, |interiorMean X (m K) ω i - ∫ x, X i 0 x ∂μ| + B K ω < ε := by
  let b (i : ι) := ∫ x, X i 0 x ∂μ
  let err (n : ℕ) (ω : Ω) := ∑ i, |interiorMean X n ω i - b i|
  let R (n : ℕ) (ω : Ω) := min (err n ω) ε
  have hnR (n : ℕ) (ω : Ω) : 0 ≤ R n ω :=
    le_min (sum_nonneg fun i _ => abs_nonneg _) hε.le
  have hR (n : ℕ) (ω : Ω) : ‖R n ω‖ ≤ ε := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnR n ω)]
    exact min_le_right _ _
  have hmeas (n : ℕ) : AEStronglyMeasurable (R n) μ := by
    have hav (i : ι) : AEMeasurable (fun ω => interiorMean X n ω i) μ := by
      unfold interiorMean
      apply AEMeasurable.div_const
      exact Finset.aemeasurable_sum (f := X i) (range n) fun j _ => (hid i j).aemeasurable_fst
    exact ((Finset.aemeasurable_sum (f := fun i ω => |interiorMean X n ω i - b i|) univ fun i _ =>
      ((hav i).sub aemeasurable_const).abs).min aemeasurable_const).aestronglyMeasurable
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => R n ω) atTop (𝓝 0) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => interiorMean X n ω i) atTop (𝓝 (b i)) :=
      ae_all_iff.mpr fun i => strong_law_ae_real (X i) (hi i) (hind i) (hid i)
    filter_upwards [hall] with ω hω
    have her : Tendsto (fun n => err n ω) atTop (𝓝 0) := by
      simpa [err] using tendsto_finset_sum univ
        (fun i _ => ((hω i).sub (tendsto_const_nhds (x := b i))).abs)
    simpa only [min_eq_left hε.le] using her.min (tendsto_const_nhds (x := ε))
  have hlim : Tendsto (fun n => ∫ ω, R n ω ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ : Ω => ε) hmeas (integrable_const ε)
      (fun n => Eventually.of_forall (hR n)) (f := fun _ => (0 : ℝ)) hconv
  filter_upwards [hsmall, (hlim.comp hm).eventually (gt_mem_nhds (half_pos hε))] with K hK hk
  change (∫ ω, R (m K) ω ∂μ) < ε / 2 at hk
  have hr : Integrable (R (m K)) μ := (integrable_const ε).mono' (hmeas _) <|
    Eventually.of_forall (hR (m K))
  by_contra! hbad
  have ha : ∀ᵐ ω ∂μ, ε ≤ R (m K) ω + B K ω := by
    filter_upwards [hn K, hgood K] with ω hω hg
    change 0 ≤ B K ω at hω
    by_contra! hv
    have hbε : B K ω < ε := by linarith [hnR (m K) ω]
    obtain ⟨i, hi'⟩ := hbad ω hg hω hbε
    have hle : |interiorMean X (m K) ω i - b i| ≤ err (m K) ω :=
      single_le_sum (f := fun i => |interiorMean X (m K) ω i - b i|)
        (fun j _ => abs_nonneg _) (mem_univ i)
    change ε ≤ |interiorMean X (m K) ω i - b i| + B K ω at hi'
    unfold R at hv
    rcases min_choice (err (m K) ω) ε with he | he <;> rw [he] at hv <;> linarith
  have hle := integral_mono_ae (integrable_const ε) (hr.add (hb K)) ha
  change (∫ _ : Ω, ε ∂μ) ≤ (∫ ω, R (m K) ω + B K ω ∂μ) at hle
  rw [integral_add hr (hb K), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
  linarith

/-- The coordinate at any site has exactly the original input law. -/
theorem cell_product_eval (μ : Measure Ω) [IsProbabilityMeasure μ] (j : ℕ) :
    MeasurePreserving (fun w : ℕ → Ω => w j) (Measure.infinitePi (fun _ : ℕ => μ)) μ := by
  refine ⟨measurable_pi_apply j, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply j) hS]
  have h := Measure.infinitePi_pi (fun _ : ℕ => μ) (s := {j}) (t := fun _ => S)
    (fun _ _ => hS)
  have he : Set.pi (↑({j} : Finset ℕ)) (fun _ : ℕ => S) = (fun w : ℕ → Ω => w j) ⁻¹' S := by
    ext w
    simp [Set.mem_pi]
  rw [he, Finset.prod_singleton] at h
  exact h

/-- The samples on different cells are independent under the product law. -/
theorem cell_product_indep (μ : Measure Ω) [IsProbabilityMeasure μ] :
    iIndepFun (fun (j : ℕ) (w : ℕ → Ω) => w j) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S t ht
  have he : (⋂ j ∈ S, (fun w : ℕ → Ω => w j) ⁻¹' t j) = Set.pi (↑S) t := by
    ext w
    simp [Set.mem_pi]
  rw [he, Measure.infinitePi_pi _ ht]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← Measure.map_apply (measurable_pi_apply j) (ht j hj), (cell_product_eval μ j).map_eq]

/-- Apply the selection lemma to independent observations of any probability
law. An arbitrary integrable vector of cell statistics may be sampled. -/
theorem select_product_cells (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ι → Ω → ℝ) (hf : ∀ i, Measurable (F i)) (hi : ∀ i, Integrable (F i) μ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (B : ℕ → (ℕ → Ω) → ℝ)
    (hb : ∀ K, Integrable (B K) (Measure.infinitePi (fun _ : ℕ => μ)))
    (hn : ∀ K, 0 ≤ᵐ[Measure.infinitePi (fun _ : ℕ => μ)] B K) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ᶠ K in atTop, (∫ w, B K w ∂Measure.infinitePi (fun _ : ℕ => μ)) ≤ ε / 2)
    (good : ℕ → (ℕ → Ω) → Prop)
    (hgood : ∀ K, ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ), good K w) :
    ∀ᶠ K in atTop, ∃ w, good K w ∧ 0 ≤ B K w ∧ B K w < ε ∧
      ∀ i, |(∑ j ∈ range (m K), F i (w j)) / (m K : ℝ) - ∫ x, F i x ∂μ| + B K w < ε := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let X (i : ι) (j : ℕ) (w : ℕ → Ω) := F i (w j)
  have hX (i : ι) (j : ℕ) : Measure.map (X i j) ν = Measure.map (F i) μ := by
    change Measure.map (F i ∘ fun w : ℕ → Ω => w j) ν = _
    unfold ν
    rw [← Measure.map_map (hf i) (measurable_pi_apply j), (cell_product_eval μ j).map_eq]
  have hmX (i : ι) (j : ℕ) : Measurable (X i j) := (hf i).comp (measurable_pi_apply j)
  have hsame (i : ι) : IdentDistrib (X i 0) (F i) ν μ :=
    ⟨(hmX i 0).aemeasurable, (hf i).aemeasurable, hX i 0⟩
  have hx (i : ι) : Integrable (X i 0) ν := (hsame i).integrable_iff.mpr (hi i)
  have hind (i : ι) : Pairwise ((IndepFun · · ν) on X i) := by
    intro j k hjk
    exact ((cell_product_indep μ).indepFun hjk).comp (hf i) (hf i)
  have hid (i : ι) (j : ℕ) : IdentDistrib (X i j) (X i 0) ν ν :=
    ⟨(hmX i j).aemeasurable, (hmX i 0).aemeasurable, (hX i j).trans (hX i 0).symm⟩
  have he (i : ι) : (∫ w, X i 0 w ∂ν) = ∫ x, F i x ∂μ := (hsame i).integral_eq
  have h := select_cells X hx hind hid m hm B hb hn hε hsmall good hgood
  simp only [he] at h
  exact h

#print axioms cell_product_eval
#print axioms cell_product_indep
#print axioms select_product_cells
#print axioms interiorMean
#print axioms select_cells

end Paper2.Period
