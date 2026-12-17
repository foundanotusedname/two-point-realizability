import Pilot.Paper2Full.PeriodUniformPhase
import Pilot.Paper2Full.PeriodTuple

/-!
# Integrated approximation bounds for actual observations

The target side uses only local finiteness and integrability. The phase
side is computed directly using labels, so no measurable enumeration of the
target point set is required.
-/

open Set MeasureTheory
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 1800000
variable {d k p Ω : Type} [Fintype d] [Fintype k] [Fintype p] [MeasurableSpace Ω]

theorem observable_difference {X : Set (d → ℝ)}
    (hx : ∀ C : Set (d → ℝ), IsCompact C → (X ∩ C).Finite)
    {f g H : (k → d → ℝ) → ℝ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hH : HasCompactSupport H) {δ : ℝ}
    (he : ∀ x, |f x - g x| ≤ H x * δ) :
    |observable f X - observable g X| ≤ observable H X * δ := by
  classical
  let K := (tsupport f ∪ tsupport g) ∪ tsupport H
  have hk : IsCompact K := (hf.union hg).union hH
  let S : Set (d → ℝ) := ⋃ i : k, (fun y : k → d → ℝ => y i) '' K
  have hs : IsCompact S := isCompact_iUnion fun i => hk.image (continuous_apply i)
  let W := (hx S hs).toFinset
  let B := Finset.univ.image (fun y : k → ↥W => fun i => (y i).val)
  let G (F : (k → d → ℝ) → ℝ) (y : k → d → ℝ) :=
    if Function.Injective y ∧ (∀ i, y i ∈ X) then F y else 0
  have hsum (F : (k → d → ℝ) → ℝ) (hF : tsupport F ⊆ K) :
      observable F X = ∑ y ∈ B, G F y := by
    change (∑' y, G F y) = _
    apply tsum_eq_sum
    intro y hy
    unfold G
    split_ifs with h
    · by_contra hn
      have hY := hF (subset_tsupport F hn)
      have hm (i : k) : y i ∈ W := (hx S hs).mem_toFinset.mpr
        ⟨h.2 i,mem_iUnion.mpr ⟨i,_,hY,rfl⟩⟩
      exact hy (Finset.mem_image.mpr ⟨fun i => ⟨y i,hm i⟩,Finset.mem_univ _,rfl⟩)
    · rfl
  rw [hsum f (fun _ h => Or.inl (Or.inl h)),hsum g (fun _ h => Or.inl (Or.inr h)),
    hsum H (fun _ h => Or.inr h),← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro y _
  unfold G
  split_ifs
  · exact he y
  · simp

theorem integrated_difference {μ : Measure Ω} {α : Type} (L : (α → ℝ) → Ω → ℝ)
    {f g H : α → ℝ} {δ : ℝ} (G : ℝ → ℝ) (hG : ∀ a b, |G a - G b| ≤ |a - b|)
    (hi : Integrable (fun x => G (L f x)) μ) (hj : Integrable (fun x => G (L g x)) μ)
    (hk : Integrable (L H) μ) (he : ∀ᵐ x ∂μ, |L f x - L g x| ≤ L H x * δ) :
    |(∫ x, G (L f x) ∂μ) - ∫ x, G (L g x) ∂μ| ≤ (∫ x, L H x ∂μ) * δ := by
  rw [← integral_sub hi hj,← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hk.mul_const δ)
  filter_upwards [he] with x hx
  rw [Real.norm_eq_abs]
  exact (hG _ _).trans hx

variable [DecidableEq d]

theorem average_difference {V : Matrix d (d ⊕ p) ℝ} (hv : IsUnit (basis V).det)
    {f g H : (k → d → ℝ) → ℝ} (hf : Continuous f) (hsf : HasCompactSupport f)
    (hg : Continuous g) (hsg : HasCompactSupport g) (hH : Continuous H) (hsH : HasCompactSupport H)
    (G : ℝ → ℝ) (hc : Continuous G) (hG : ∀ a b, |G a - G b| ≤ |a - b|)
    {δ : ℝ} (he : ∀ x, |f x - g x| ≤ H x * δ) :
    |average f G V - average g G V| ≤ average H id V * δ := by
  apply integrated_difference (μ := volume.restrict (Icc (0 : d → ℝ) 1))
    (fun F u => factorial F V u) (f := f) (g := g) (H := H) G hG
    (integrable_phase hv hf hsf hc) (integrable_phase hv hg hsg hc)
    (integrable_phase hv hH hsH continuous_id)
  filter_upwards [ae_restrict_mem (show MeasurableSet (Icc (0 : d → ℝ) 1) from measurableSet_Icc)]
    with u hu
  apply factorial_difference hv hu ((hsf.union hsg).union hsH) f g H _ he
  intro x hx
  exact ⟨Classical.byContradiction fun h => hx (Or.inl (Or.inl (subset_tsupport f h))),
    Classical.byContradiction fun h => hx (Or.inl (Or.inr (subset_tsupport g h))),
    Classical.byContradiction fun h => hx (Or.inr (subset_tsupport H h))⟩

#print axioms observable_difference
#print axioms integrated_difference
#print axioms average_difference

end Paper2.Period
