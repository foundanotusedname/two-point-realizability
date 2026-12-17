import Pilot.Paper2Full.PeriodPhaseMean
import Pilot.Paper2Full.PeriodBound
import Pilot.Paper2Full.SaturationRange

/-!
# Uniform bounds for local observations at a fixed distance table

Only the limiting configurations subject to the distance constraint are
used in the packing estimate. The radius and bound may both depend on
the test. The packing constant may depend on the template.
-/

open Set MeasureTheory Filter Topology Metric Paper2.Saturation
noncomputable section
namespace Paper2.Period

set_option maxHeartbeats 2000000
variable {d m : ℕ} {k : Type} [Fintype k]
  {V : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ}

theorem test_on_cube {f : (k → Fin d → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ (n : ℕ) (A : ℝ), 0 ≤ A ∧ (∀ y, |f y| ≤ A) ∧
      ∀ y, f y ≠ 0 → ∀ i, y i ∈ cube d n := by
  have hk : IsCompact (⋃ i : k, (fun y : k → Fin d → ℝ => y i) '' tsupport f) :=
    isCompact_iUnion fun i => hs.image (continuous_apply i)
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨n,hn⟩ := (radius_top.eventually (eventually_ge_atTop r)).exists
  obtain ⟨a,ha⟩ := (hs.image hc).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨n,max a 0,le_max_right _ _,?_,?_⟩
  · intro y
    by_cases h : f y = 0
    · rw [h,abs_zero]
      exact le_max_right _ _
    have h' := ha (show f y ∈ f '' tsupport f from ⟨y,subset_tsupport _ h,rfl⟩)
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h'
    exact h'.trans (le_max_left _ _)
  · intro y hy i
    exact (closedBall_subset_closedBall hn) (hr (mem_iUnion.mpr ⟨i,y,subset_tsupport _ hy,rfl⟩))

theorem supported_observation [Nonempty (Fin d)] (hv : generic V)
    {f : (k → Fin d → ℝ) → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    {G : ℝ → ℝ} (hG : Continuous G) :
    ∃ r M : ℝ, 0 ≤ r ∧ 0 ≤ M ∧
      (∀ X Y, X ∩ closedBall 0 r = Y ∩ closedBall 0 r →
        G (observable f X) = G (observable f Y)) ∧
      (∀ X, supported V X → |G (observable f X)| ≤ M) := by
  obtain ⟨n,A,hA,hf,hw⟩ := test_on_cube hc hs
  obtain ⟨C,_,hp⟩ := packing hv
  let B := (C * (2 * radius n)^d) ^ Fintype.card k * A
  obtain ⟨M,hM⟩ := ((show IsCompact (Icc (-B) B) from isCompact_Icc).image hG).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨radius n,max M 0,(radius_pos n).le,le_max_right _ _,?_,?_⟩
  · intro X Y he
    apply congrArg G
    apply observable_congr hw
    intro x hx
    exact ⟨fun h => (show x ∈ Y ∩ closedBall 0 (radius n) by rw [← he]; exact ⟨h,hx⟩).1,
      fun h => (show x ∈ X ∩ closedBall 0 (radius n) by rw [he]; exact ⟨h,hx⟩).1⟩
  · intro X hX
    obtain ⟨hfin,hn⟩ := hp X hX n
    have hd : (hfin.toFinset.card : ℝ) ≤ C * (2 * radius n)^d := by
      simpa only [Set.ncard_eq_toFinset_card _ hfin] using hn
    have hb : |observable f X| ≤ B := (observable_bound hfin hw hA hf).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd _) hA)
    have hz := hM (show G (observable f X) ∈ G '' Icc (-B) B from ⟨_,abs_le.mp hb,rfl⟩)
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hz
    exact hz.trans (le_max_left _ _)

#print axioms test_on_cube
#print axioms supported_observation

end Paper2.Period
