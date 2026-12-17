import Pilot.Paper2Full.PeriodFinish

/-!
# Countable simultaneous approximation in the coordinates of the paper

Finite windows and test bounds follow from the compact supports. The only
moment required of the given point sets is the second local count moment.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3000000

variable {d Ω : Type} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [DecidableEq d] in
theorem common_bounds {ι : Type} [Finite ι] {n : ι → ℕ}
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (hf : ∀ i, Continuous (f i))
    (hfc : ∀ i, HasCompactSupport (f i)) :
    ∃ r : ℝ, 0 < r ∧ (∀ i y, f i y ≠ 0 → ∀ j, y j ∈ window d r) ∧
      ∀ i y, |f i y| ≤ r := by
  classical
  have hb (i : ι) : ∃ c : ℝ, ∀ y ∈ tsupport (f i), ‖y‖ ≤ c ∧ |f i y| ≤ c := by
    have hi : IsCompact (tsupport (f i)) := hfc i
    obtain ⟨R,hR⟩ := hi.isBounded.exists_norm_le
    obtain ⟨C,hC⟩ := (hi.image (hf i)).isBounded.exists_norm_le
    refine ⟨max R C,fun y hy => ⟨(hR y hy).trans (le_max_left _ _),?_⟩⟩
    rw [← Real.norm_eq_abs]
    exact (hC _ (mem_image_of_mem _ hy)).trans (le_max_right _ _)
  choose c hc using hb
  obtain ⟨R,hR⟩ := (Set.finite_range c).bddAbove
  have hu (i : ι) : c i ≤ max 1 R := (hR (Set.mem_range_self i)).trans (le_max_right _ _)
  have hp : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 R,hp,?_,?_⟩
  · intro i y hy j k
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (y j) k).trans ((norm_le_pi_norm y j).trans
      ((hc i y (subset_tsupport (f i) hy)).1.trans (hu i)))
  · intro i y
    by_cases h : f i y = 0
    · simpa only [h, abs_zero] using hp.le
    · exact (hc i y (subset_tsupport (f i) h)).2.trans (hu i)

/-- Generic templates with growing motif sizes may approximate stationary
nonergodic laws. The zero-th member is the marked mass-one first test. -/
theorem series_templates [Nonempty d] {n : ℕ → ℕ}
    (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (T : (d → ℝ) → Ω → Ω) (hp : ∀ v, MeasurePreserving (T v) μ μ)
    (hmeas : Measurable T.uncurry)
    (ht : ∀ v x y, y ∈ X (T v x) ↔ (fun i => v i + y i) ∈ X x)
    (hm : ∀ r, 0 < r → Measurable (massAt X hx r))
    (hi : ∀ r, 0 < r → Integrable (fun x => massAt X hx r x ^ 2) μ)
    (f : ∀ i, (Fin (n i) → d → ℝ) → ℝ) (g : ℕ → ℝ → ℝ)
    (hn : ∀ i, n i ≤ 2) (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    (hg : ∀ i, g i = id ∨ ((∀ y, 0 ≤ f i y) ∧ g i = fun t => Real.exp (-t)))
    (hobs : ∀ i, Measurable (fun x => g i (observable (f i) (X x))))
    (j : Fin (n 0)) (he : n 0 = 1)
    {φ : (d → ℝ) → ℝ} (hc : Continuous φ) (hφs : HasCompactSupport φ)
    (hu : (∫ x, φ x ∂volume) = 1) (hφ : ∀ y, f 0 y = φ (y j)) (hid : g 0 = id)
    (hpos : 0 < ∫ x, g 0 (observable (f 0) (X x)) ∂μ) :
    ∃ (m : ℕ → ℕ) (W : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
      (∀ l, 3 ≤ m l ∧ generic (W l) ∧ IsUnit (basis (W l)).det) ∧
      ∀ i, Tendsto (fun l => average (f i) (g i) (W l)) atTop
        (𝓝 (∫ x, g i (observable (f i) (X x)) ∂μ)) := by
  classical
  apply countable_templates f g (fun i => ∫ x, g i (observable (f i) (X x)) ∂μ)
  intro l ε hε
  let F := fun i : Fin (l+1) => f i.val
  let G := fun i : Fin (l+1) => g i.val
  have hG (i : Fin (l+1)) := usual_transform (F i) (G i) (hg i.val)
  obtain ⟨r,hr,hs,hC⟩ := common_bounds (n := fun i : Fin (l+1) => n i.val) F
    (fun i => hf i.val) (fun i => hfc i.val)
  obtain ⟨m,hm',V,hV,hd,hclose⟩ := finite_generic_templates
    (n := fun i : Fin (l+1) => n i.val) X hx T hp hmeas ht hr hε (hm r hr) (hi r hr)
    F G (fun i => hn i.val) (fun i => hf i.val) (fun i => hfc i.val) (fun i => (hG i).1)
    hs zero_le_one hr.le hC (fun i => (hG i).2.1) (fun i => (hG i).2.2)
    (fun i => hobs i.val) ⟨0,Nat.succ_pos l⟩ j he hc hφs hu hφ hid hpos
  exact ⟨m,hm',V,hV,hd,fun i h => hclose ⟨i,Nat.lt_succ_of_le h⟩⟩

#print axioms common_bounds
#print axioms series_templates

end Paper2.Period
