import Pilot.Paper2Full.GenericDense

/-!
# Local statistics of periodic configurations

Paper 2, lines 613–621 and 643–651. Particles are indexed by their motif
column and their full integer translation vector. Distinct indices are kept
even if two points coincide. All phase averages use Lebesgue measure on the
unit cube, which already has mass one.
-/

open Matrix Set Filter Topology MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1400000

variable {d p k : Type} [Fintype d] [DecidableEq d] [Fintype p] [Fintype k]

/-- The period columns of the joint matrix. -/
def basis (V : Matrix d (d ⊕ p) ℝ) := V.submatrix id Sum.inl

/-- The motif offset, indexed by the right block. -/
def offset (V : Matrix d (d ⊕ p) ℝ) (j : p) : d → ℝ := fun i => V i (.inr j)

/-- Periodic sample translated by the phase `L u`. -/
def point (V : Matrix d (d ⊕ p) ℝ) (u : d → ℝ) (a : p × (d → ℤ)) : d → ℝ :=
  basis V *ᵥ ((fun i => (a.2 i : ℝ)) + u) + offset V a.1

omit [DecidableEq d] [Fintype p] in
theorem continuous_point (a : p × (d → ℤ)) :
    Continuous (fun z : Matrix d (d ⊕ p) ℝ × (d → ℝ) => point z.1 z.2 a) := by
  have hoff : Continuous (fun z : Matrix d (d ⊕ p) ℝ × (d → ℝ) => offset z.1 a.1) :=
    continuous_pi fun i => (show Continuous
      (fun z : Matrix d (d ⊕ p) ℝ × (d → ℝ) => z.1) from continuous_fst).matrix_elem i (Sum.inr a.1)
  have hL : Continuous (fun z : Matrix d (d ⊕ p) ℝ × (d → ℝ) => basis z.1) :=
    continuous_fst.matrix_submatrix id Sum.inl
  have hu : Continuous (fun z : Matrix d (d ⊕ p) ℝ × (d → ℝ) =>
      (fun i => (a.2 i : ℝ)) + z.2) := continuous_const.add continuous_snd
  exact (hL.matrix_mulVec hu).add hoff

omit [DecidableEq d] in
theorem unit_cube_mass : volume (Icc (0 : d → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]
  simp

omit [DecidableEq d] in
theorem integer_preimage_finite {C : Set (d → ℝ)} (hc : IsCompact C) :
    {z : d → ℤ | (fun i => (z i : ℝ)) ∈ C}.Finite := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : d → ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let D := Icc (-(n : ℤ)) (n : ℤ)
  letI : Fintype D := (Set.finite_Icc _ _).fintype
  apply (Set.finite_range (fun a : d → ↥D => fun i => (a i).val)).subset
  intro z hz
  have hm : ‖fun i => (z i : ℝ)‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hz
  have h (i : d) : |(z i : ℝ)| ≤ (n : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact le_trans (norm_le_pi_norm (fun j => (z j : ℝ)) i) (hm.trans hn.le)
  have hmD (i : d) : z i ∈ D := by
    change -(n : ℤ) ≤ z i ∧ z i ≤ (n : ℤ)
    exact_mod_cast abs_le.mp (h i)
  exact ⟨fun i => ⟨z i, hmD i⟩, rfl⟩

/-- A single finite set of labels works throughout a neighborhood of the
period and motif and for every phase in the closed unit cube. -/
theorem finite_window {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {K : Set (d → ℝ)} (hk : IsCompact K) :
    ∃ s : Finset (p × (d → ℤ)), ∀ᶠ W in 𝓝 V, ∀ u ∈ Icc (0 : d → ℝ) 1,
      ∀ a, point W u a ∈ K → a ∈ s := by
  classical
  have ho : IsOpen {W : Matrix d (d ⊕ p) ℝ | (basis W).det ≠ 0} :=
    isOpen_ne_fun (continuous_id.matrix_submatrix id Sum.inl).matrix_det continuous_const
  letI : LocallyCompactSpace (Matrix d (d ⊕ p) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (d → d ⊕ p → ℝ))
  obtain ⟨B, hbc, hbi, hbo⟩ := exists_compact_subset ho (x := V) hv.ne_zero
  have hb := mem_interior_iff_mem_nhds.mp hbi
  let D := B ×ˢ (Icc (0 : d → ℝ) 1 ×ˢ K)
  have hD : IsCompact D := hbc.prod (isCompact_Icc.prod hk)
  let recover (j : p) (z : Matrix d (d ⊕ p) ℝ × (d → ℝ) × (d → ℝ)) :=
    (basis z.1)⁻¹ *ᵥ (z.2.2 - offset z.1 j) - z.2.1
  have hcont (j : p) : ContinuousOn (recover j) D := by
    intro z hz
    have hi : ContinuousAt Ring.inverse (basis z.1).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (hbo hz.1)
    have hp : Continuous (fun x : Matrix d (d ⊕ p) ℝ × (d → ℝ) × (d → ℝ) => x.1) :=
      continuous_fst
    have hinv : ContinuousAt (fun x : Matrix d (d ⊕ p) ℝ × (d → ℝ) × (d → ℝ) =>
        (basis x.1)⁻¹) z :=
      (continuousAt_matrix_inv _ hi).comp
        (f := fun x : Matrix d (d ⊕ p) ℝ × (d → ℝ) × (d → ℝ) => basis x.1)
        (hp.matrix_submatrix id Sum.inl).continuousAt
    have ha : Continuous (fun x : Matrix d (d ⊕ p) ℝ × (d → ℝ) × (d → ℝ) =>
        x.2.2 - offset x.1 j) := continuous_snd.snd.sub
      (continuous_pi fun i => hp.matrix_elem i (Sum.inr j))
    apply ContinuousAt.continuousWithinAt
    have hmul : Continuous (fun x : Matrix d d ℝ × (d → ℝ) => x.1 *ᵥ x.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact (hmul.continuousAt.comp (hinv.prodMk ha.continuousAt)).sub
      continuous_snd.fst.continuousAt
  have hc : IsCompact (⋃ j, recover j '' D) :=
    isCompact_iUnion fun j => hD.image_of_continuousOn (hcont j)
  refine ⟨(Set.finite_univ.prod (integer_preimage_finite hc)).toFinset, ?_⟩
  filter_upwards [hb] with W hw
  intro u hu a ha
  rw [Set.Finite.mem_toFinset]
  refine ⟨Set.mem_univ _, mem_iUnion.mpr ⟨a.1, ⟨(W, u, point W u a), ⟨hw, hu, ha⟩, ?_⟩⟩⟩
  change (basis W)⁻¹ *ᵥ (point W u a - offset W a.1) - u = _
  rw [point, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hbo hw)), Matrix.one_mulVec,
    add_sub_cancel_right]

/-- The ordered factorial statistic. Its terms are indexed by all tuples of
particles, with the noninjective tuples removed before evaluating the sum. -/
def factorial (f : (k → d → ℝ) → ℝ) (V : Matrix d (d ⊕ p) ℝ) (u : d → ℝ) : ℝ := by
  classical
  exact ∑' a : k → p × (d → ℤ), if Function.Injective a then f (point V u ∘ a) else 0

/-- Continuous transformation of the statistic, averaged over uniform phase.
The identity gives factorial moments, and `x ↦ exp (-x)` gives Laplace tests
at order one. -/
def average (f : (k → d → ℝ) → ℝ) (g : ℝ → ℝ) (V : Matrix d (d ⊕ p) ℝ) : ℝ :=
  ∫ u in Icc (0 : d → ℝ) 1, g (factorial f V u) ∂volume

/-- Locally the infinite factorial statistic agrees on the whole phase cube
with a globally continuous finite sum. -/
theorem local_factorial {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ F : Matrix d (d ⊕ p) ℝ × (d → ℝ) → ℝ, Continuous F ∧
      ∀ᶠ W in 𝓝 V, ∀ u ∈ Icc (0 : d → ℝ) 1, factorial f W u = F (W, u) := by
  classical
  let K : Set (d → ℝ) := ⋃ i : k, (fun x : k → d → ℝ => x i) '' tsupport f
  have hk : IsCompact K := isCompact_iUnion fun i => hfc.image (continuous_apply i)
  obtain ⟨s, hs⟩ := finite_window hv hk
  let t := Finset.univ.image (fun a : k → ↥s => fun i => (a i).val)
  let A (a : k → p × (d → ℤ)) (z : Matrix d (d ⊕ p) ℝ × (d → ℝ)) :=
    if Function.Injective a then f (point z.1 z.2 ∘ a) else 0
  refine ⟨fun z => ∑ a ∈ t, A a z, continuous_finset_sum _ (fun a _ => ?_), ?_⟩
  · by_cases h : Function.Injective a
    · simp only [A, if_pos h]
      exact hf.comp (continuous_pi fun i => continuous_point (a i))
    · simp only [A, if_neg h]
      exact continuous_const
  filter_upwards [hs] with W hw
  intro u hu
  unfold factorial
  apply tsum_eq_sum
  intro a ha
  split_ifs
  · by_contra hne
    have ht : point W u ∘ a ∈ tsupport f := subset_tsupport _ hne
    have hm (i : k) : a i ∈ s := hw u hu (a i) (mem_iUnion.mpr ⟨i, _, ht, rfl⟩)
    exact ha (Finset.mem_image.mpr ⟨fun i => ⟨a i, hm i⟩, Finset.mem_univ _, rfl⟩)
  · rfl

/-- The transformed local statistic has a finite Lebesgue integral over
all phases of every nonsingular periodic template. -/
theorem integrable_phase {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun u => g (factorial f V u)) (Icc (0 : d → ℝ) 1) volume := by
  obtain ⟨F, hF, he⟩ := local_factorial hv hf hfc
  have hc : Continuous (fun u : d → ℝ => g (F (V, u))) :=
    hg.comp (hF.comp (continuous_const.prodMk continuous_id))
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply hc.continuousOn.congr
  intro u hu
  exact congrArg g (he.self_of_nhds u hu)

/-- Continuity under simultaneous changes of the period and all motif entries. -/
theorem continuousAt_average {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f : (k → d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {g : ℝ → ℝ} (hg : Continuous g) : ContinuousAt (average f g) V := by
  obtain ⟨F, hF, he⟩ := local_factorial hv hf hfc
  letI : LocallyCompactSpace (Matrix d (d ⊕ p) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (d → d ⊕ p → ℝ))
  letI : FirstCountableTopology (Matrix d (d ⊕ p) ℝ) :=
    inferInstanceAs (FirstCountableTopology (d → d ⊕ p → ℝ))
  have hall : Continuous (fun W => ∫ u in Icc (0 : d → ℝ) 1, g (F (W, u)) ∂volume) :=
    continuous_parametric_integral_of_continuous
      (f := fun W u => g (F (W, u))) (hg.comp hF) isCompact_Icc
  apply hall.continuousAt.congr
  filter_upwards [he] with W hw
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact congrArg g (hw u hu).symm

/-- Every strict finite family of local test tolerances survives an arbitrarily
small joint perturbation to algebraic independence. -/
theorem generic_approximation {ι : Type} [Finite ι] {n : ι → ℕ}
    {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {U : Set (Matrix d (d ⊕ p) ℝ)} (hu : U ∈ 𝓝 V)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, Continuous (g i)) (target tol : ι → ℝ)
    (h : ∀ i, |average (f i) (g i) V - target i| < tol i) :
    ∃ W ∈ U, generic W ∧ IsUnit (basis W).det ∧
      ∀ i, |average (f i) (g i) W - target i| < tol i := by
  have he : ∀ᶠ W in 𝓝 V, ∀ i, |average (f i) (g i) W - target i| < tol i := by
    apply Filter.eventually_all.mpr
    intro i
    have hc := continuousAt_average hv (hf i) (hfc i) (hg i)
    exact (hc.sub continuousAt_const).abs.eventually (gt_mem_nhds (h i))
  obtain ⟨W, ⟨hw, ht⟩, hgen, hi⟩ := generic_periodic_perturbation (inter_mem hu he)
  exact ⟨W, hw, hgen, hi, ht⟩

/-- In particular, a joint algebraically independent perturbation can preserve
all members of a prescribed finite family to any positive accuracy. -/
theorem generic_phase_close {ι : Type} [Finite ι] {n : ι → ℕ}
    {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {U : Set (Matrix d (d ⊕ p) ℝ)} (hu : U ∈ 𝓝 V)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, Continuous (g i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ U, generic W ∧ IsUnit (basis W).det ∧
      ∀ i, |average (f i) (g i) W - average (f i) (g i) V| < ε := by
  exact generic_approximation hv hu f g hf hfc hg (fun i => average (f i) (g i) V)
    (fun _ => ε) (fun i => by simpa using hε)

/-- Diagonal perturbations for countably many local statistics. The number of
motif columns may vary arbitrarily with the template index. Even with prescribed
neighborhoods the perturbations preserve every existing test limit. -/
theorem generic_diagonal {m n : ℕ → ℕ}
    (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ) (hv : ∀ l, IsUnit (basis (V l)).det)
    {U : ∀ l, Set (Matrix d (d ⊕ Fin (m l)) ℝ)} (hu : ∀ l, U l ∈ 𝓝 (V l))
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ℕ → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, Continuous (g i)) :
    ∃ W : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ,
      (∀ l, W l ∈ U l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      (∀ i, Tendsto (fun l => average (f i) (g i) (W l) - average (f i) (g i) (V l))
        atTop (𝓝 0)) ∧
      ∀ (i : ℕ) (b : ℝ), Tendsto (fun l => average (f i) (g i) (V l)) atTop (𝓝 b) →
        Tendsto (fun l => average (f i) (g i) (W l)) atTop (𝓝 b) := by
  have pick (l : ℕ) : ∃ W ∈ U l, generic W ∧ IsUnit (basis W).det ∧
      ∀ i : Fin (l+1), |average (f i.val) (g i.val) W - average (f i.val) (g i.val) (V l)| <
        1 / ((l : ℝ) + 1) := by
    exact generic_phase_close (ι := Fin (l+1)) (n := fun i => n i.val) (hv l) (hu l)
      (fun i => f i.val) (fun i => g i.val) (fun i => hf i.val) (fun i => hfc i.val)
      (fun i => hg i.val) (by positivity)
  choose W hw hgen hi hclose using pick
  have herr (i : ℕ) : Tendsto (fun l => average (f i) (g i) (W l) - average (f i) (g i) (V l))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun l => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop i] with l hl
    rw [Real.dist_eq, sub_zero]
    exact (hclose l ⟨i, Nat.lt_succ_of_le hl⟩).le
  refine ⟨W, fun l => ⟨hw l, hgen l, hi l⟩, herr, ?_⟩
  intro i b hb
  simpa only [sub_add_cancel, zero_add] using (herr i).add hb

#print axioms basis
#print axioms offset
#print axioms point
#print axioms continuous_point
#print axioms unit_cube_mass
#print axioms integer_preimage_finite
#print axioms finite_window
#print axioms factorial
#print axioms average
#print axioms local_factorial
#print axioms integrable_phase
#print axioms continuousAt_average
#print axioms generic_approximation
#print axioms generic_phase_close
#print axioms generic_diagonal

end Paper2.Period
