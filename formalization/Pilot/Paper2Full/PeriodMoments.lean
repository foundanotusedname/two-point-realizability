import Pilot.Paper2Full.PeriodCore
import Pilot.Paper2Full.PeriodRotation

/-!
# Moment and Laplace tests using common majorants

Signed moment convergence for a determining family first gives convergence
for every signed kernel. In particular it provides all the majorants needed
for the nonnegative Laplace class.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 3000000
variable {d k Ω : Type} [Fintype d] [DecidableEq d] [Fintype k] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev MomentList := ℕ ⊕ (ℕ × ℕ)

omit [DecidableEq d] in
theorem observable_nonnegative {f : (k → d → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (X : Set (d → ℝ)) : 0 ≤ observable f X := by
  classical
  unfold observable
  apply tsum_nonneg
  intro y
  split_ifs
  · exact hf _
  · exact le_rfl

omit [IsProbabilityMeasure μ] in
theorem moment_family (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x => observable f (X x)) μ) :
    ∃ F : MomentList → (k → d → ℝ) → ℝ,
      (∀ i, Continuous (F i) ∧ HasCompactSupport (F i)) ∧
      ∀ (m : ℕ → ℕ) (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
        (∀ l, IsUnit (basis (V l)).det) →
        (∀ i, Tendsto (fun l => average (F i) id (V l)) atTop
          (𝓝 (∫ x, observable (F i) (X x) ∂μ))) →
        ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Tendsto (fun l => average f id (V l)) atTop (𝓝 (∫ x, observable f (X x) ∂μ)) := by
  obtain ⟨F,H,hF,hH,ht⟩ := test_class (μ := μ) (k := k) X hx (fun _ => True) trivial
    id continuous_id (fun _ _ => le_rfl) (fun f hc hs _ => hi f hc hs) (fun f hc hs _ => hi f hc hs)
  refine ⟨Sum.elim H (fun z => F z.1 z.2),?_,?_⟩
  · rintro (n | ⟨n,j⟩)
    · exact ⟨(hH n).1,(hH n).2.1⟩
    · exact ⟨(hF n j).1,(hF n j).2.1⟩
  · intro m V hv hu f hc hs
    exact ht m V hv (fun n j => hu (.inr (n,j))) (fun n => hu (.inl n)) f hc hs trivial

theorem laplace_family (X : Ω → Set (d → ℝ))
    (hx : ∀ x, ∀ C : Set (d → ℝ), IsCompact C → (X x ∩ C).Finite)
    (hi : ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f →
      Integrable (fun x => observable f (X x)) μ) :
    ∃ F : ℕ × ℕ → (k → d → ℝ) → ℝ,
      (∀ i, Continuous (F i) ∧ HasCompactSupport (F i) ∧ ∀ y, 0 ≤ F i y) ∧
      ∀ (m : ℕ → ℕ) (V : ∀ l, Matrix d (d ⊕ Fin (m l)) ℝ),
        (∀ l, IsUnit (basis (V l)).det) →
        (∀ i, Tendsto (fun l => average (F i) (fun a => Real.exp (-a)) (V l)) atTop
          (𝓝 (∫ x, Real.exp (-observable (F i) (X x)) ∂μ))) →
        (∀ H : (k → d → ℝ) → ℝ, Continuous H → HasCompactSupport H →
          Tendsto (fun l => average H id (V l)) atTop (𝓝 (∫ x, observable H (X x) ∂μ))) →
        ∀ f : (k → d → ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
          Tendsto (fun l => average f (fun a => Real.exp (-a)) (V l)) atTop
            (𝓝 (∫ x, Real.exp (-observable f (X x)) ∂μ)) := by
  let G (a : ℝ) := Real.exp (-(max a 0))
  have hc : Continuous G := by unfold G; fun_prop
  have hg (f : (k → d → ℝ) → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
      Integrable (fun x => G (observable f (X x))) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (hc.comp_aestronglyMeasurable (hi f hf hs).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
  have htarg (f : (k → d → ℝ) → ℝ) (hn : ∀ x, 0 ≤ f x) (x : Ω) :
      G (observable f (X x)) = Real.exp (-observable f (X x)) := by
    unfold G
    rw [max_eq_left (observable_nonnegative hn _)]
  obtain ⟨F,H,hF,hH,ht⟩ := test_class (μ := μ) (k := k) X hx (fun f => ∀ y, 0 ≤ f y)
    (fun _ => le_rfl) G hc laplace_contraction (fun f h s _ => hg f h s) (fun f h s _ => hi f h s)
  refine ⟨fun z => F z.1 z.2,fun z => hF z.1 z.2,?_⟩
  intro m V hv hu hlim f hf hs hn
  have hcl (n j : ℕ) : Tendsto (fun l => average (F n j) G (V l)) atTop
      (𝓝 (∫ x, G (observable (F n j) (X x)) ∂μ)) := by
    have hpos := (hF n j).2.2
    simp only [htarg (F n j) hpos]
    unfold G
    simp only [laplace_extension (F n j) hpos]
    exact hu (n,j)
  have ht' := ht m V hv hcl (fun n => hlim (H n) (hH n).1 (hH n).2.1) f hf hs hn
  simp only [htarg f hn] at ht'
  unfold G at ht'
  simp only [laplace_extension f hn] at ht'
  exact ht'

#print axioms observable_nonnegative
#print axioms moment_family
#print axioms laplace_family

end Paper2.Period
