import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! Smooth separation on the radius line. This permits infinitely many allowed
lengths without local products or choices of ordered distance tables. -/
open Set Metric Filter
open scoped Topology ContDiff
noncomputable section
namespace Paper2.Selection

theorem smooth_separator {A B : Set ℝ} (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) := by
  obtain ⟨u,hu,hcu,hnu⟩ := ha.isOpen_compl.exists_smooth_support_eq
  obtain ⟨v,hv,hcv,hnv⟩ := hb.isOpen_compl.exists_smooth_support_eq
  have hu0 (x : ℝ) : 0 ≤ u x := (hnu (mem_range_self x)).1
  have hv0 (x : ℝ) : 0 ≤ v x := (hnv (mem_range_self x)).1
  have eu (x : ℝ) : u x ≠ 0 ↔ x ∉ A := by
    change x ∈ Function.support u ↔ x ∈ Aᶜ
    rw [hu]
  have ev (x : ℝ) : v x ≠ 0 ↔ x ∉ B := by
    change x ∈ Function.support v ↔ x ∈ Bᶜ
    rw [hv]
  have hsum (x : ℝ) : 0 < u x + v x := by
    by_cases hx : x ∈ A
    · exact add_pos_of_nonneg_of_pos (hu0 x) (lt_of_le_of_ne (hv0 x)
        ((ev x).mpr (fun h => Set.disjoint_left.mp hd hx h)).symm)
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hu0 x) ((eu x).mpr hx).symm) (hv0 x)
  refine ⟨fun x => u x / (u x + v x),hcu.div (hcu.add hcv) (fun x => (hsum x).ne'),?_,?_,?_⟩
  · intro x
    exact ⟨div_nonneg (hu0 x) (hsum x).le, (div_le_one (hsum x)).mpr (le_add_of_nonneg_right (hv0 x))⟩
  · intro x hx
    have h : u x = 0 := Classical.byContradiction fun e => (eu x).mp e hx
    change u x / (u x + v x) = 0
    rw [h,zero_div]
  · intro x hx
    have h : v x = 0 := Classical.byContradiction fun e => (ev x).mp e hx
    change u x / (u x + v x) = 1
    rw [h,add_zero,div_self ((eu x).mpr (fun e => Set.disjoint_left.mp hd e hx))]

theorem smooth_profile {b ε R H : ℝ} {D : Set ℝ} (hne : D.Nonempty) (_hb : 0 < b)
    (hw : ∀ t ∈ D, b ≤ t) (he : 0 < ε) (heb : ε ≤ b/3) (hr : b/3 ≤ R) (hh : 0 ≤ H) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ Icc 0 (10*H)) ∧
      (∀ t, t ≤ R → ε ≤ infDist t D → f t = 10*H) ∧
      (∀ t, R+1 ≤ t ∨ infDist t D ≤ ε/3 → f t = 0) ∧
      (∀ t, t ≤ b/3 → f t = 10*H) := by
  let A := {t : ℝ | R+1 ≤ t} ∪ {t : ℝ | infDist t D ≤ ε/3}
  let B := {t : ℝ | t ≤ R} ∩ {t : ℝ | ε ≤ infDist t D}
  have hc : Continuous (fun t => infDist t D) := continuous_infDist_pt D
  have ha : IsClosed A := (isClosed_le continuous_const continuous_id).union
    (isClosed_le hc continuous_const)
  have hB : IsClosed B := (isClosed_le continuous_id continuous_const).inter
    (isClosed_le continuous_const hc)
  have hdis : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro t (ht|ht) ⟨hu,hv⟩
    · change R+1 ≤ t at ht
      change t ≤ R at hu
      linarith
    · change infDist t D ≤ ε/3 at ht
      change ε ≤ infDist t D at hv
      linarith
  obtain ⟨u,hcu,hbnd,hz,ho⟩ := smooth_separator ha hB hdis
  have hH : 0 ≤ 10*H := by positivity
  refine ⟨fun t => (10*H)*u t,contDiff_const.mul hcu,fun t => ⟨mul_nonneg hH (hbnd t).1,
    mul_le_of_le_one_right hH (hbnd t).2⟩,?_,?_,?_⟩
  · intro t ht hu
    change 10*H * u t = 10*H
    rw [ho t ⟨ht,hu⟩,mul_one]
  · intro t ht
    change 10*H * u t = 0
    rw [hz t ht,mul_zero]
  · intro t ht
    have hdist : ε ≤ infDist t D := by
      apply (le_infDist hne).mpr
      intro y hy
      rw [Real.dist_eq]
      exact (show ε ≤ -(t-y) by linarith [hw y hy]).trans (neg_le_abs _)
    change 10*H * u t = 10*H
    rw [ho t ⟨ht.trans hr,hdist⟩,mul_one]

#print axioms smooth_separator
#print axioms smooth_profile
end Paper2.Selection
end
